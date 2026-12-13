/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistInit
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Inner Flip Loop (`wl_mrg_flipLoopExpr` / `wl_mrg_flipLoop_wp`) -/

/-- QBE IR subexpression for the `for (u32 flip = 0; flip < 2; flip++)` loop (`G06`) plus
post-flip grow/rehash check inside `kissat_congruence_worklist_merge_body`. -/
private noncomputable def wl_mrg_flipLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr valPtr gLen ctrlOff tlim htOffBv htSzIn rcntIn tkIn bktOff64 tailOff64 : V i64)
    (occBkt32 lit32 rep32 ep : V i32) (isUnit : V .bool)
    (kDone : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun Js4 =>
    .cons (fun (p6 : Tup V [i64, i32]) =>
      .group (fun _Js5 =>
        .cons (fun (_p7 : Tup V []) =>
          wl_mrg_postFlipRehashExpr hp scrPtr gLen ctrlOff tlim htOffBv htSzIn p6.fst rcntIn ep
            kDone)
        .nil) fun Js5 =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p6.snd.fst, (.imm 2, ()))⟩ fun p7 =>
      .jnz (.var p7.fst)
        (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p8 =>
         .load i64 (.var p8.fst) fun ld =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p9 =>
         .jnz (.var p9.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p6.fst, (.var tlim, ()))⟩ fun p10 =>
            .jnz (.var p10.fst)
              (.group (fun _Js =>
                .cons (fun (p11 : Tup V [i32]) =>
                  .group (fun _Js =>
                    .cons (fun (p12 : Tup V [i32]) =>
                      .group (fun _Js =>
                        .cons (fun (_p13 : Tup V []) =>
                          .let_ ⟨.sub i32, (.var occBkt32, (.imm 1, ()))⟩ fun p14 =>
                          .let_ ⟨.and i32, (.var p11.fst, (.var p14.fst, ()))⟩ fun p15 =>
                          .let_ ⟨.zext 32 64, (.var p15.fst, ())⟩ fun p16 =>
                          .let_ ⟨.add i64, (.var bktOff64, (.var p16.fst, ()))⟩ fun p17 =>
                          .let_ ⟨.mul i64, (.var p17.fst, (.imm 4, ()))⟩ fun p18 =>
                          .let_ ⟨.add i64, (.var scrPtr, (.var p18.fst, ()))⟩ fun p19 =>
                          .load i32 (.var p19.fst) fun ld =>
                          .let_ ⟨.zext 32 64, (.var p15.fst, ())⟩ fun p20 =>
                          .let_ ⟨.add i64, (.var bktOff64, (.var p20.fst, ()))⟩ fun p21 =>
                          .let_ ⟨.mul i64, (.var p21.fst, (.imm 4, ()))⟩ fun p22 =>
                          .let_ ⟨.add i64, (.var scrPtr, (.var p22.fst, ()))⟩ fun p23 =>
                          .store (t := i32) (.imm 4294967295) (.var p23.fst)
                            (.let_ ⟨.zext 32 64, (.var p15.fst, ())⟩ fun p24 =>
                             .let_ ⟨.add i64, (.var tailOff64, (.var p24.fst, ()))⟩ fun p25 =>
                             .let_ ⟨.mul i64, (.var p25.fst, (.imm 4, ()))⟩ fun p26 =>
                             .let_ ⟨.add i64, (.var scrPtr, (.var p26.fst, ()))⟩ fun p27 =>
                             .store (t := i32) (.imm 4294967295) (.var p27.fst)
                               (wl_mrg_bktLoopExpr hp scrPtr valPtr ctrlOff tlim htOffBv htSzIn
                                 p6.fst bktOff64 tailOff64 occBkt32 p15.fst p11.fst p12.fst ep ld
                                 isUnit
                                 (fun p28 =>
                                   .let_ ⟨.add i32, (.var p6.snd.fst, (.imm 1, ()))⟩ fun p =>
                                   .jump Js4.fst (.var p28.fst, (.var p.fst, ()))))))
                        .nil) fun Js =>
                      .jnz (.var isUnit)
                        (.let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p =>
                         .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                         .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                         .store (t := i32) (.imm 4294967293) (.var p.fst)
                           (.let_ ⟨.add i64, (.var ctrlOff, (.imm 11, ()))⟩ fun p =>
                            .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                            .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                            .store (t := i32) (.imm 0) (.var p.fst) (.jump Js.fst ())))
                        (.let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p =>
                         .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                         .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                         .store (.var p11.fst) (.var p.fst)
                           (.let_ ⟨.add i64, (.var ctrlOff, (.imm 11, ()))⟩ fun p =>
                            .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                            .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                            .store (.var p12.fst) (.var p.fst) (.jump Js.fst ()))))
                    .nil) fun Js =>
                  .let_ ⟨.cmp .eq i32 .bool rfl, (.var p6.snd.fst, (.imm 0, ()))⟩ fun p =>
                  .jnz (.var p.fst)
                    (.jump Js.fst (.var rep32, ()))
                    (.let_ ⟨.xor i32, (.var rep32, (.imm 1, ()))⟩ fun p =>
                     .jump Js.fst (.var p.fst, ())))
                .nil) fun Js =>
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var p6.snd.fst, (.imm 0, ()))⟩ fun p =>
              .jnz (.var p.fst)
                (.jump Js.fst (.var lit32, ()))
                (.let_ ⟨.xor i32, (.var lit32, (.imm 1, ()))⟩ fun p =>
                 .jump Js.fst (.var p.fst, ())))
              (.jump Js5.fst ()))
           (.jump Js5.fst ()))
        (.jump Js5.fst ()))
    .nil) fun Js =>
  .jump Js.fst (.var tkIn, (.imm 0, ()))

/-- WP lemma for `wl_mrg_flipLoopExpr`. -/
private theorem wl_mrg_flipLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp g_len ctrl_off tlim ht_sz_in rcnt_in tk_in : BitVec 64}
    {lit32 rep32 ep : BitVec 32} {is_unit : Bool}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kDone : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz_in.toNat) (hht_ub : ht_sz_in.toNat < 2 ^ 30)
    (hht_ge : g_len.toNat ≤ ht_off) (hht_hi : ht_off + ht_sz_in.toNat ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat)
    (hlit_lt : lit32.toNat < 2 * ha.cur_vars.toNat)
    (hrep_lt : rep32.toNat < 2 * ha.cur_vars.toNat)
    (hrep_eq : is_unit = false → LitEquiv (cnfOfClauses F_cur) lit32.toNat rep32.toNat)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len.toNat 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len.toNat ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len.toNat ht_off ht_sz_in.toNat)
    (hocca : ha.inconsistent = 0#64 ∧ tk_in.toNat < tlim.toNat →
      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsa.scratch_buf)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkDone : ∀ (p10 : Tup Val [i64, i64, i64]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      0 < p10.fst.toNat → p10.fst.toNat < 2 ^ 30 →
      ht_off + p10.fst.toNat ≤ h0.scratch_cap.toNat →
      tk_in.toNat ≤ p10.snd.fst.toNat → p10.snd.fst.toNat ≤ tlim.toNat + 1 →
      (p10.snd.fst = tk_in →
        hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 →
      CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off p10.fst.toNat →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len.toNat ht_off p10.fst.toNat →
      (hb.inconsistent = 0#64 ∧ p10.snd.fst.toNat < tlim.toNat →
        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsb.scratch_buf) →
      EvHeap hb hp vsb R mb → wp Γ Q X (kDone p10) mb) :
    wp Γ Q X (wl_mrg_flipLoopExpr hp h0.scratch_buf h0.values g_len ctrl_off tlim
      (BitVec.ofNat 64 ht_off) ht_sz_in rcnt_in tk_in
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) lit32 rep32 ep is_unit kDone) ma := by
  unfold wl_mrg_flipLoopExpr
  refine wp_loop_inv
    (fun (p6 : Tup Val [i64, i32]) mb =>
      ∃ hb vsb,
        p6.snd.fst.toNat ≤ 2 ∧
        tk_in.toNat ≤ p6.fst.toNat ∧ p6.fst.toNat ≤ tlim.toNat + 1 ∧
        (p6.fst = tk_in →
          hb.trail_end = ha.trail_end ∧
          vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) ∧
        vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
        vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
        CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb ∧
        CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
        CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 ∧
        CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
          occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat ∧
        CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
          vsb.scratch_buf g_len.toNat ht_off ht_sz_in.toNat ∧
        (hb.inconsistent = 0#64 ∧ p6.fst.toNat < tlim.toNat →
          CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
            vsb.scratch_buf) ∧
        EvHeap hb hp vsb R mb)
    (fun p6 _ => 2 - p6.snd.fst.toNat)
    ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨ha, vsa, by decide, Nat.le_refl _, by omega, fun _ => ⟨rfl, rfl⟩, rfl, rfl,
          hca, hclra, hseqa, hlaya, hhta, hocca, hma⟩
  · rintro J ⟨tk, flip, ⟨⟩⟩ mb ⟨hb, vsb, hfl_le, htk_lo, htk_hi, htk_eq, hc4, hc8,
      hcb, hclrb, hseqb, hlayb, hhtb, hoccb, hmb⟩ hstep
    dsimp only at hfl_le htk_lo htk_hi htk_eq hoccb
    refine wp_join_group (fun (_ : Tup Val []) m => mb = m) ?_ ?_
    · rintro _Js5 ⟨⟩ _ rfl
      refine wl_mrg_postFlipRehash_wp Γ hEval hg_pos hg_le hht_pos hht_ub hht_ge hht_hi hctrl_lt
        htlim_ub htk_hi hcb hclrb hseqb hlayb hhtb hoccb hmb hUnsatRet ?_
      intro p10 hc_h vsc mc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      dsimp only at h4 h6
      exact hkDone p10 hc_h vsc mc h1 h2 h3 (by omega) h5
        (fun h => by
          have htk_c : p10.snd.fst = tk := BitVec.eq_of_toNat_eq (by
            have := congrArg BitVec.toNat h; omega)
          have htk_a : tk = tk_in := htk_c.symm.trans h
          exact ⟨(h6 htk_c).1.trans (htk_eq htk_a).1, (h6 htk_c).2.trans (htk_eq htk_a).2⟩)
        (h7.trans hc4) (h8.trans hc8) h9 h10 h11 h12 h13 h14 h15
    · intro Js5 hJ5
      have hmb_sav := hmb
      dsimp only [FullHdr.At, EvHeap] at hmb
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i h_fl h_inc
            have hfl_lt : flip.toNat < 2 := by simpa using h_fl
            have hinc0 : hb.inconsistent = 0#64 := by simpa using h_inc
            have htk_lt : tk.toNat < tlim.toNat := by simpa using hc
            have hocc_ok := hoccb ⟨hinc0, htk_lt⟩
            have hcv_eq : hb.cur_vars = ha.cur_vars :=
              hcb.hdr.cur_vars.trans hca.hdr.cur_vars.symm
            have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
            have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
            have hsc_lt : hb.scratch_cap.toNat < dimacsBound := hcb.core.caps.scratch_cap_lt
            have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
              hcb.arr_lens .scratch_buf (by decide)
            have hctrl_b := wl_ctrl_eqs hsc_lt hscr_len hlayb
            have hlayb_u := hlayb
            rcases hlayb_u with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho_pos, ho_max, hpow,
              _, hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
            -- Join `p11` (`lit'` = `if flip == 0 then lit32 else lit32 ^^^ 1`)
            refine wp_join_group
              (fun (p11 : Tup Val [i32]) m => mb = m ∧
                p11.fst.toNat < 2 * hb.cur_vars.toNat ∧
                p11.fst = if flip = 0#32 then lit32 else lit32 ^^^ 1#32)
              ?_ ?_
            · rintro _Js11 ⟨litP, ⟨⟩⟩ _ ⟨rfl, hlitP_lt, hlitP_eq⟩
              dsimp only at hlitP_lt hlitP_eq
              -- Join `p12` (`r` = `if flip == 0 then rep32 else rep32 ^^^ 1`)
              refine wp_join_group
                (fun (p12 : Tup Val [i32]) m => mb = m ∧
                  p12.fst.toNat < 2 * hb.cur_vars.toNat ∧
                  (is_unit = false → LitEquiv (cnfOfClauses F_cur) litP.toNat p12.fst.toNat))
                ?_ ?_
              · rintro _Js12 ⟨r32, ⟨⟩⟩ _ ⟨rfl, hr_lt, hr_eq⟩
                -- Join `p13` (after storing `ctrl[10], ctrl[11]`)
                refine wp_join_group
                  (fun (_p13 : Tup Val []) mc =>
                    ∃ vsc,
                      vsc.scratch_buf.length = hb.scratch_cap.toNat ∧
                      vsc.scratch_buf[ctrl_off.toNat + 4]? =
                        vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                      vsc.scratch_buf[ctrl_off.toNat + 5]? =
                        vsb.scratch_buf[ctrl_off.toNat + 5]? ∧
                      vsc.scratch_buf[ctrl_off.toNat + 8]? =
                        vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                      (let mode := vsc.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
                       let dst := vsc.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
                       mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
                         dst.toNat < 2 * hb.cur_vars.toNat ∧
                         LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat) ∧
                      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsc ∧
                      CongLitMarksClear hb.max_vars.toNat vsc.lit_mark ∧
                      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat
                        vsc.scratch_buf g_len.toNat 0 ∧
                      CongCtrlLayout hb vsc.scratch_buf g_len.toNat ctrl_off.toNat
                        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat ∧
                      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsc.scratch_buf
                        vsc.scratch_buf g_len.toNat ht_off ht_sz_in.toNat ∧
                      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                        vsc.scratch_buf ∧
                      EvHeap hb hp vsc R mc)
                  ?_ ?_
                · rintro _Js13 ⟨⟩ mc ⟨vsc, hlen_c, hc4c, hc5c, hc8c, hmode_c, hcc, hclrc,
                    hseqc, hlayc, hhtc, hoccc, hmc⟩
                  let b32 := litP &&& (BitVec.ofNat 32 occ_bkt - 1#32)
                  have hb_eq : b32.toNat = litP.toNat % occ_bkt :=
                    cong_and_sub1_u32_eq_mod hpow litP
                  have hb_lt : b32.toNat < occ_bkt := by rw [hb_eq]; exact Nat.mod_lt _ ho_pos
                  have hb_and : litP.toNat &&& (occ_bkt - 1) = b32.toNat := by
                    have hob_n : (BitVec.ofNat 32 occ_bkt).toNat = occ_bkt := by
                      unfold congOccBktMax at ho_max
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    dsimp only [b32]
                    rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                      rw [hob_n]; exact ho_pos)), hob_n]; rfl
                  have hbkt_idx_lt : bkt_off + b32.toNat < vsc.scratch_buf.length := by omega
                  have htl_idx_lt : tail_off + b32.toNat < vsc.scratch_buf.length := by omega
                  let bktHead := vsc.scratch_buf[bkt_off + b32.toNat]'hbkt_idx_lt
                  let scr_pop := (vsc.scratch_buf.set (bkt_off + b32.toNat) 4294967295#32).set
                    (tail_off + b32.toNat) 4294967295#32
                  have hmc_c := wl_carve_scr hmc
                  clear hmc
                  rw [hscr_ptr]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i pk1 pk1_h _ _ m_p pk2 pk2_h _ hm_p
                      have hpk2 : pk2 = scr_pop := by
                        have hpk1 : pk1 = vsc.scratch_buf.set (bkt_off + b32.toNat)
                            4294967295#32 := by
                          simpa [hctrl_b.2.2.2.1, hb_and] using pk1_h
                        simpa [hpk1, hctrl_b.2.2.2.2.1, hb_and] using pk2_h
                      have hpop := wlMergeBktOk_pop_bkt hlayc hlen_c hoccc hb_lt
                      obtain ⟨rem, hbkt_p⟩ := hpop
                      have hne_pop : ∀ idx, idx < tail_off ∨ ht_off ≤ idx →
                          scr_pop[idx]? = vsc.scratch_buf[idx]? := fun idx h => by
                        dsimp only [scr_pop]
                        rw [List.getElem?_set_ne (by rcases h with _ | _ <;> omega),
                          List.getElem?_set_ne (by rcases h with _ | _ <;> omega)]
                      have hlen_p : scr_pop.length = hb.scratch_cap.toNat := by
                        simp [scr_pop, hlen_c]
                      have hres_self : hb.set_res_sz hb.res_sz = hb := by cases hb; rfl
                      have hm_pack : EvHeap hb hp (vsc.set .scratch_buf scr_pop) R m_p := by
                        have hp : EvHeap (hb.set_res_sz hb.res_sz) hp
                            (vsc.set .scratch_buf scr_pop) R m_p := by
                          apply wl_pack_set_scr (rs' := hb.res_sz)
                          rw [hres_self]; rw [hpk2] at hm_p; framecalc using hm_p
                        rwa [hres_self] at hp
                      have hcp : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0
                          (vsc.set .scratch_buf scr_pop) := by
                        have := wl_mrg_coreState_set_scr_res (rs' := hb.res_sz) hcc hlen_p
                        rwa [hres_self] at this
                      have hsb_p : (vsc.set .scratch_buf scr_pop).scratch_buf = scr_pop :=
                        ArrVals.get_set_self vsc .scratch_buf scr_pop
                      have hlay_p : CongCtrlLayout hb scr_pop g_len.toNat ctrl_off.toNat
                          occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat :=
                        wl_ctrl_same_of_agree hlayc (by simp [scr_pop])
                          (fun idx hidx => hne_pop idx (Or.inl (by omega)))
                      have hseq_p : CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat
                          scr_pop g_len.toNat 0 :=
                        congGateSeqOk_frame_slice
                          (fun idx _ hi => hne_pop idx (Or.inl (by omega))) hseqc
                      have hht_p : CongHtInv congAndArityMax F_cur hb.cur_vars.toNat
                          scr_pop scr_pop g_len.toNat ht_off ht_sz_in.toNat := fun k hk => by
                        rw [hne_pop (ht_off + k) (Or.inr (by omega))]
                        rcases hhtc k hk with he | ht | ⟨hg, hin⟩
                        · exact Or.inl he
                        · exact Or.inr (Or.inl ht)
                        · exact Or.inr (Or.inr
                            ⟨congGateAt_frame (fun idx hi => hne_pop idx (Or.inl (by omega))) hg,
                             congGateInSeq_frame (fun idx hi => hne_pop idx (Or.inl (by omega)))
                               hin⟩)
                      have hclrp : CongLitMarksClear hb.max_vars.toNat
                          (vsc.set .scratch_buf scr_pop).lit_mark := by
                        rw [show (vsc.set .scratch_buf scr_pop).lit_mark = vsc.lit_mark from
                          ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsc
                            (by decide) scr_pop]
                        exact hclrc
                      have hmode_p :
                          let mode := scr_pop[ctrl_off.toNat + 10]?.getD 0#32
                          let dst := scr_pop[ctrl_off.toNat + 11]?.getD 0#32
                          mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
                            dst.toNat < 2 * hb.cur_vars.toNat ∧
                            LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat := by
                        rw [hne_pop (ctrl_off.toNat + 10) (Or.inl (by omega)),
                          hne_pop (ctrl_off.toNat + 11) (Or.inl (by omega))]
                        exact hmode_c
                      have hbkt_hd_eq : bktHead =
                          vsc.scratch_buf[bkt_off + b32.toNat]?.getD 0xFFFFFFFF#32 := by
                        dsimp only [bktHead]
                        rw [List.getElem?_eq_getElem hbkt_idx_lt, Option.getD_some]
                      have hht_sz_of : BitVec.ofNat 64 ht_sz_in.toNat = ht_sz_in := by bv_alg
                      rw [← hscr_ptr, ← hht_sz_of]
                      refine wl_mrg_bktLoop_wp Γ hEval hg_pos hg_le hht_pos hht_ub hht_ge hht_hi
                        hctrl_lt htlim_ub (by omega) hb_lt hr_lt (by rw [hsb_p]; exact hmode_p)
                        hcp hclrp (hsb_p ▸ hseq_p) (hsb_p ▸ hlay_p) (hsb_p ▸ hht_p)
                        (by rw [hsb_p]; simp only [hb_and]
                            change WlMergeBktOk _ _ _ _ _ _ scr_pop bktHead rem
                            rw [hbkt_hd_eq]; exact hbkt_p)
                        hm_pack hUnsatRet ?_
                      intro p28 hd vsd md htk_lo_d htk_hi_d htk_eq_d hd4 hd8 _ _ hcd hclrd
                        hseqd hlayd hhtd hocc_eq hocc_ne hmd
                      dsimp only at htk_lo_d htk_hi_d htk_eq_d
                      have hfl1 : (flip + 1).toNat = flip.toNat + 1 := by bv_alg
                      sym =>
                        fsteps_nogrp
                        · ftactic => omega
                        · ftactic =>
                            refine ⟨hd, vsd, by omega, by omega, htk_hi_d, ?_,
                              hd4.trans (by rw [hsb_p, hne_pop (ctrl_off.toNat + 4)
                                (Or.inl (by omega))]; exact hc4c),
                              hd8.trans (by rw [hsb_p, hne_pop (ctrl_off.toNat + 8)
                                (Or.inl (by omega))]; exact hc8c),
                              hcd, hclrd, hseqd, hlayd, hhtd, ?_, hmd⟩
                            · intro h_eq_in
                              have htk_d : p28.fst = tk := BitVec.eq_of_toNat_eq (by
                                have := congrArg BitVec.toNat h_eq_in; omega)
                              have htk_a : tk = tk_in := htk_d.symm.trans h_eq_in
                              refine ⟨(htk_eq_d htk_d).1.trans (htk_eq htk_a).1,
                                (htk_eq_d htk_d).2.trans ?_⟩
                              rw [hsb_p, hne_pop (ctrl_off.toNat + 5) (Or.inl (by omega)), hc5c]
                              exact (htk_eq htk_a).2
                            · rintro ⟨hd_inc, hd_tk⟩
                              by_cases hnd_e : p28.snd.fst = 4294967295#32
                              · exact hocc_eq hnd_e
                              · rcases hocc_ne hnd_e with hinc_n | htk_ge
                                · exact absurd hd_inc hinc_n
                                · omega
                · intro Js13 hJ13
                  have hmb_c := wl_carve_scr hmb_sav
                  clear hmb
                  rw [hscr_ptr]
                  have hmk_mode : ∀ (v10 v11 : BitVec 32) (m_s : Mem 64)
                      (hmode_v : v10 ≠ 4294967295#32 ∧ v10 ≠ 4294967294#32 ∧
                        v10 ≠ 4294967293#32 →
                        v11.toNat < 2 * hb.cur_vars.toNat ∧
                        LitEquiv (cnfOfClauses F_cur) v10.toNat v11.toNat),
                      let scr_m := (vsb.scratch_buf.set (ctrl_off.toNat + 10) v10).set
                        (ctrl_off.toNat + 11) v11
                      (Eq (hb.At hp) ⋆ array (t := i32) hb.scratch_buf scr_m ⋆
                        (ArrSet hb (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsb ⋆ R)) m_s →
                      ∃ vsc,
                        vsc.scratch_buf.length = hb.scratch_cap.toNat ∧
                        vsc.scratch_buf[ctrl_off.toNat + 4]? =
                          vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                        vsc.scratch_buf[ctrl_off.toNat + 5]? =
                          vsb.scratch_buf[ctrl_off.toNat + 5]? ∧
                        vsc.scratch_buf[ctrl_off.toNat + 8]? =
                          vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                        (let mode := vsc.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
                         let dst := vsc.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
                         mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
                           dst.toNat < 2 * hb.cur_vars.toNat ∧
                           LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat) ∧
                        CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsc ∧
                        CongLitMarksClear hb.max_vars.toNat vsc.lit_mark ∧
                        CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat
                          vsc.scratch_buf g_len.toNat 0 ∧
                        CongCtrlLayout hb vsc.scratch_buf g_len.toNat ctrl_off.toNat
                          occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat ∧
                        CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsc.scratch_buf
                          vsc.scratch_buf g_len.toNat ht_off ht_sz_in.toNat ∧
                        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                          vsc.scratch_buf ∧
                        EvHeap hb hp vsc R m_s := by
                    intro v10 v11 m_s hmode_v scr_m hm_s
                    have hm10 := wl_mrg_set_mode_pres 10 (Or.inl rfl) hlayb hscr_len hseqb hhtb
                      (fun (_ : True) => hocc_ok) (mval := v10)
                    have hm11 := wl_mrg_set_mode_pres 11 (Or.inr rfl) hm10.2.1 hm10.1 hm10.2.2.1
                      hm10.2.2.2.1 hm10.2.2.2.2 (mval := v11)
                    have hres_self : hb.set_res_sz hb.res_sz = hb := by cases hb; rfl
                    have hm_p : EvHeap hb hp (vsb.set .scratch_buf scr_m) R m_s := by
                      have hp : EvHeap (hb.set_res_sz hb.res_sz) hp
                          (vsb.set .scratch_buf scr_m) R m_s := by
                        apply wl_pack_set_scr (rs' := hb.res_sz)
                        rw [hres_self]; framecalc using hm_s
                      rwa [hres_self] at hp
                    have hc_m : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0
                        (vsb.set .scratch_buf scr_m) := by
                      have := wl_mrg_coreState_set_scr_res (rs' := hb.res_sz) hcb hm11.1
                      rwa [hres_self] at this
                    have hsb_m : (vsb.set .scratch_buf scr_m).scratch_buf = scr_m :=
                      ArrVals.get_set_self vsb .scratch_buf scr_m
                    have hctrl_m : ∀ j, j < 10 →
                        scr_m[ctrl_off.toNat + j]? = vsb.scratch_buf[ctrl_off.toNat + j]? :=
                      fun j hj => by
                        dsimp only [scr_m]
                        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    have h10_v : scr_m[ctrl_off.toNat + 10]?.getD 0#32 = v10 := by
                      dsimp only [scr_m]
                      rw [List.getElem?_set_ne (by omega),
                        List.getElem?_set_self (by omega), Option.getD_some]
                    have h11_v : scr_m[ctrl_off.toNat + 11]?.getD 0#32 = v11 := by
                      dsimp only [scr_m]
                      rw [List.getElem?_set_self (by simp [hscr_len]; omega), Option.getD_some]
                    exact ⟨vsb.set .scratch_buf scr_m, by rw [hsb_m]; exact hm11.1,
                      by rw [hsb_m, hctrl_m 4 (by decide)]; exact hc4,
                      by rw [hsb_m, hctrl_m 5 (by decide)],
                      by rw [hsb_m, hctrl_m 8 (by decide)]; exact hc8,
                      by rw [hsb_m, h10_v, h11_v]; exact hmode_v,
                      hc_m,
                      by rw [show (vsb.set .scratch_buf scr_m).lit_mark = vsb.lit_mark from
                          ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsb
                            (by decide) scr_m]; exact hclrb,
                      by rw [hsb_m]; exact hm11.2.2.1,
                      by rw [hsb_m]; exact hm11.2.1,
                      by rw [hsb_m]; exact hm11.2.2.2.1,
                      by rw [hsb_m]; exact hm11.2.2.2.2 trivial,
                      hm_p⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i pk1 pk1_h _ _ m_s pk2 pk2_h _ hm_s
                        have hpk2 : pk2 = (vsb.scratch_buf.set (ctrl_off.toNat + 10)
                            4294967293#32).set (ctrl_off.toNat + 11) 0#32 := by
                          rw [pk2_h, pk1_h]
                        rw [hpk2] at hm_s
                        exact hmk_mode 4294967293#32 0#32 m_s
                          (fun h => absurd rfl h.2.2) (by framecalc using hm_s)
                    · ftactic =>
                        rename_i pk1 pk1_h _ _ m_s pk2 pk2_h _ hm_s
                        have his_f : is_unit = false := by simpa using hc
                        have hpk2 : pk2 = (vsb.scratch_buf.set (ctrl_off.toNat + 10) litP).set
                            (ctrl_off.toNat + 11) r32 := by
                          rw [pk2_h, pk1_h]
                        rw [hpk2] at hm_s
                        exact hmk_mode litP r32 m_s
                          (fun _ => ⟨hr_lt, hr_eq his_f⟩) (by framecalc using hm_s)
              · intro Js12 hJ12
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hfl0 : flip = 0#32 := by simpa using hc
                      refine ⟨rfl, by rw [hcv_eq]; exact hrep_lt, fun hf => ?_⟩
                      rw [hlitP_eq]; simp only [hfl0, ↓reduceIte]; exact hrep_eq hf
                  · ftactic =>
                      have hfln : flip ≠ 0#32 := by simpa using hc
                      refine ⟨rfl, wl_mrg_bv32_xor1_lt (by rw [hcv_eq]; exact hrep_lt),
                        fun hf => ?_⟩
                      rw [hlitP_eq]; simp only [hfln, ↓reduceIte]
                      exact wl_mrg_litEquiv_xor1 (hrep_eq hf)
            · intro Js11 hJ11
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfl0 : flip = 0#32 := by simpa using hc
                    exact ⟨rfl, by rw [hcv_eq]; exact hlit_lt, by simp [hfl0]⟩
                · ftactic =>
                    have hfln : flip ≠ 0#32 := by simpa using hc
                    exact ⟨rfl, wl_mrg_bv32_xor1_lt (by rw [hcv_eq]; exact hlit_lt), by simp [hfln]⟩
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => rfl

/-! ## 2. Pure State Helpers for Outer Worklist Loop -/

private theorem wl_mrg_meas_dec {W occ_bkt ctrl_off max_vars tlim u_b u_d tk_b tk_d : Nat}
    {hb hd : FullHdr} {vsb vsd : ArrVals}
    (hW : W = max_vars + occ_bkt + 1)
    (htk_lt : tk_b < tlim) (hlo : tk_b ≤ tk_d)
    (hdec : tk_d > tk_b ∨
      (hd.trail_end.toNat - u_d) + (vsd.scratch_buf[ctrl_off + 5]?.getD 0#32).toNat <
      (hb.trail_end.toNat - u_b) + (vsb.scratch_buf[ctrl_off + 5]?.getD 0#32).toNat)
    (hte_d : hd.trail_end.toNat ≤ max_vars)
    (hq_d : (vsd.scratch_buf[ctrl_off + 5]?.getD 0#32).toNat ≤ occ_bkt) :
    (tlim - tk_d) * W + (hd.trail_end.toNat - u_d) +
      (vsd.scratch_buf[ctrl_off + 5]?.getD 0#32).toNat <
    (tlim - tk_b) * W + (hb.trail_end.toNat - u_b) +
      (vsb.scratch_buf[ctrl_off + 5]?.getD 0#32).toNat := by
  rcases Nat.lt_or_eq_of_le hlo with hlt | heq
  · have h1 : tlim - tk_d + 1 ≤ tlim - tk_b := by omega
    have h2 := Nat.mul_le_mul_right W h1
    have h3 : (tlim - tk_d) * W + (max_vars + occ_bkt) < (tlim - tk_d + 1) * W := by
      rw [Nat.add_mul, Nat.one_mul, hW]; omega
    omega
  · have hs := hdec.resolve_left (by omega); rw [← heq]; omega

private theorem wl_mrg_popQ_state {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals} {hp ctrl_off : BitVec 64}
    {m_q : Mem 64} {R : Mem 64 → Prop}
    (hg_le : g_len ≤ ctrl_off.toNat)
    (hql_pos : 0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat)
    (hcb : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb)
    (hclrb : CongLitMarksClear hb.max_vars.toNat vsb.lit_mark)
    (hseqb : CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len 0)
    (hlayb : CongCtrlLayout hb vsb.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hhtb : CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
      vsb.scratch_buf g_len ht_off ht_sz)
    (hocc_ok : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsb.scratch_buf)
    (hpop_q_let : let qh := vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32
      let ql := vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32
      let qlit := vsb.scratch_buf[q_off + qh.toNat]?.getD 0#32
      let tv := qlit >>> 1#32
      let widx := inq_off + (tv >>> 5#32).toNat
      let nqh := (qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
      let mask := ~~~(1#32 <<< (tv &&& 31#32))
      let scr_q := ((vsb.scratch_buf.set (ctrl_off.toNat + 4) nqh).set
        (ctrl_off.toNat + 5) (ql - 1#32)).set
        widx (vsb.scratch_buf[widx]?.getD 0#32 &&& mask)
      (Eq (hb.At hp) ⋆ array (t := i32) hb.scratch_buf scr_q ⋆
        array (t := i8) hb.values vsb.values ⋆ array (t := i32) hb.trail vsb.trail ⋆
        (ArrSet hb (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vsb ⋆ R)) m_q) :
    let qh := vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32
    let ql := vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32
    let qlit := vsb.scratch_buf[q_off + qh.toNat]?.getD 0#32
    let tv := qlit >>> 1#32
    let widx := inq_off + (tv >>> 5#32).toNat
    let nqh := (qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
    let mask := ~~~(1#32 <<< (tv &&& 31#32))
    let scr_q := ((vsb.scratch_buf.set (ctrl_off.toNat + 4) nqh).set
      (ctrl_off.toNat + 5) (ql - 1#32)).set
      widx (vsb.scratch_buf[widx]?.getD 0#32 &&& mask)
    let vsq := vsb.set .scratch_buf scr_q
    (vsq.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
      (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat ∧
    CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsq ∧
    CongLitMarksClear hb.max_vars.toNat vsq.lit_mark ∧
    CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsq.scratch_buf g_len 0 ∧
    CongCtrlLayout hb vsq.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsq.scratch_buf
      vsq.scratch_buf g_len ht_off ht_sz ∧
    CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsq.scratch_buf ∧
    EvHeap hb hp vsq R m_q := by
  intro qh ql qlit tv widx nqh mask scr_q vsq
  have hscr_len_b : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
    hcb.arr_lens .scratch_buf (by decide)
  have hpop_q := congCtrlLayout_pop_q hlayb hscr_len_b hql_pos
  have hlayb_u := hlayb
  rcases hlayb_u with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcq_b, hqi_b, hit_b, htb_b, hbh_b, hhc_b, _, _, _⟩
  have hwidx_lt : widx < inq_off + congInqWords hb.cur_vars.toNat := hpop_q.2.2.1
  have hlen_q : scr_q.length = hb.scratch_cap.toNat := by simp [scr_q, hscr_len_b]
  have hres_self : hb.set_res_sz hb.res_sz = hb := by cases hb; rfl
  have hcq_st : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsq := by
    have := wl_mrg_coreState_set_scr_res (rs' := hb.res_sz) hcb hlen_q
    rwa [hres_self] at this
  have hsb_q : vsq.scratch_buf = scr_q := ArrVals.get_set_self vsb .scratch_buf scr_q
  have hne_q : ∀ idx, idx < ctrl_off.toNat ∨ tail_off ≤ idx →
      scr_q[idx]? = vsb.scratch_buf[idx]? := fun idx h => by
    dsimp only [scr_q]
    rw [List.getElem?_set_ne (by rcases h with _ | _ <;> omega),
      List.getElem?_set_ne (by rcases h with _ | _ <;> omega),
      List.getElem?_set_ne (by rcases h with _ | _ <;> omega)]
  have hpre_q : ∀ idx < g_len, scr_q[idx]? = vsb.scratch_buf[idx]? :=
    fun idx hi => hne_q idx (Or.inl (by omega))
  have hq5_dec : (scr_q[ctrl_off.toNat + 5]?.getD 0#32).toNat <
      (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat := by
    dsimp only [scr_q]
    rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hscr_len_b]; omega), Option.getD_some]
    have hsub : (ql - 1#32).toNat = ql.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#32 : BitVec 32).toNat ≤ _ from
        hql_pos))]; rfl
    change (ql - 1#32).toNat < ql.toNat
    have hql_p : 0 < ql.toNat := hql_pos
    omega
  have ho_le : occ_end ≤ ctrl_off.toNat := hocc_ok.2.1
  refine ⟨by rw [hsb_q]; exact hq5_dec, hcq_st,
    by rw [show vsq.lit_mark = vsb.lit_mark from
        ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsb (by decide) scr_q]; exact hclrb,
    by rw [hsb_q]; exact congGateSeqOk_frame_slice (fun idx _ hi => hpre_q idx hi) hseqb,
    by rw [hsb_q]; exact hpop_q.2.2.2,
    by rw [hsb_q]; intro k hk
       rw [hne_q (ht_off + k) (Or.inr (by omega))]
       rcases hhtb k hk with he | ht | ⟨hg, hin⟩
       · exact Or.inl he
       · exact Or.inr (Or.inl ht)
       · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_q hg, congGateInSeq_frame hpre_q hin⟩),
    by rw [hsb_q]; exact congOccListsOk_frame hocc_ok
        (fun idx hi => hne_q idx (Or.inl (by omega)))
        (fun b _ => hne_q (bkt_off + b) (Or.inr (by omega)))
        (fun b _ => hne_q (tail_off + b) (Or.inr (by omega))),
    wl_pack_scr_vals_trl hpop_q_let⟩

private theorem wl_mrg_repr_set_state {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hb : FullHdr} {vs0 vsq : ArrVals} {repr' : List (BitVec 32)}
    (hcq : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsq)
    (hclr : CongLitMarksClear hb.max_vars.toNat vsq.lit_mark)
    (hrl : repr'.length = vsq.repr.length)
    (hrep : CongReprInv F_cur (2 * hb.cur_vars.toNat) repr') :
    let vsf := vsq.set .repr repr'
    vsf.scratch_buf = vsq.scratch_buf ∧
    CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsf ∧
    CongLitMarksClear hb.max_vars.toNat vsf.lit_mark := by
  intro vsf
  have hrep_len : vsq.repr.length = 2 * hb.max_vars.toNat := hcq.arr_lens .repr (by decide)
  have hun : ∀ a, a ≠ .repr → vsf a = vsq a := fun a ha => ArrVals.get_set_ne vsq ha repr'
  have hlen_f : ArrLensOk hb congEvalGateArrs vsf := fun a ha => by
    by_cases hr : a = .repr
    · subst hr
      rw [show vsf.get .repr = repr' from ArrVals.get_set_self vsq .repr repr']
      exact hrl.trans hrep_len
    · rw [hun a hr]; exact hcq.arr_lens a ha
  have hcore_f := cg_congDenseCore_congr hcq.core rfl rfl rfl rfl rfl rfl hcq.core.cur_level_zero
    rfl rfl hcq.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  refine ⟨hun .scratch_buf (by decide),
    ⟨hlen_f, hcore_f, hcq.hdr,
      by rw [show vsf.arena = vsq.arena from hun .arena (by decide)]; exact hcq.arena_refs,
      by rw [show vsf.repr = repr' from ArrVals.get_set_self vsq .repr repr']; exact hrep,
      by rw [show vsf.glue_used = vsq.glue_used from hun .glue_used (by decide)]
         exact hcq.glue_used23_eq⟩,
    by rw [show vsf.lit_mark = vsq.lit_mark from hun .lit_mark (by decide)]; exact hclr⟩

/-! ## 3. Top-Level WP Theorem (`kissat_congruence_worklist_merge_wp`) -/

/-- Entry-level WP proof for `kissat_congruence_worklist_merge`. -/
public theorem kissat_congruence_worklist_merge_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec) :
    ∀ args m Q X, congWorklistMergeSpec args m Q X →
      Func.wp Γ kissat_congruence_worklist_merge_body args m Q X := by
  rintro ⟨hp, g_len, ctrl_off, tick_lim, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, occ_bkt, bkt_off, tail_off, inq_off, q_off, ht_off, ht_sz, R,
      hlen0, hd0, hclr0, hrepr0, hg_pos, hg_le, hseq0, hlay0, hht0, ⟨occ_end, hocc0⟩,
      hm, hQ⟩
  have hc0 : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs0 :=
    ⟨hlen0, hd0, UnitHdrFrame.refl h0, rfl, hrepr0, rfl⟩
  have hsc_lt : h0.scratch_cap.toNat < dimacsBound := hd0.caps.scratch_cap_lt
  have hscr_len0 : vs0.scratch_buf.length = h0.scratch_cap.toNat :=
    hlen0 .scratch_buf (by decide)
  have hctrl0 := wl_ctrl_eqs hsc_lt hscr_len0 hlay0
  have hlay0_u := hlay0
  rcases hlay0_u with ⟨_, hctrl_lt0, hctrl12, _, _, hs0, hs1, hs2, hs3, hs6, hs7, hs9,
    ho_pos, ho_max, hpow, hht_pos0, hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  have hht_ub0 : ht_sz < 2 ^ 30 := by unfold dimacsBound at hsc_lt; omega
  have hht_ge0 : g_len.toNat ≤ ht_off := by omega
  have hht_hi0 : ht_off + ht_sz ≤ h0.scratch_cap.toNat := hhc
  have hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m' :=
    fun h' vs' m' hc' hclr' huns hm' =>
      hQ 20#64 h' vs' m' hc'.hdr.cfg hc'.arr_lens hc'.core hclr'
        hc'.hdr.cur_vars hc'.hdr.fuel hc'.hdr.arena_len hc'.hdr.tmp_len
        hc'.hdr.min_clr_len hc'.hdr.extend_len hc'.hdr.delayed_len hc'.hdr.d_eq
        hc'.arena_refs hc'.repr_inv (Or.inr rfl) (fun _ => huns) hc'.glue_used23_eq hm'
  unfold Func.wp kissat_congruence_worklist_merge_body
  -- Outer join clamping `tick_lim` to `≤ 2^63 - 1`
  refine wp_join_group
    (fun (pt : Tup Val [i64]) mt => m = mt ∧ pt.fst.toNat ≤ 2 ^ 63 - 1)
    ?_ ?_
  · rintro _Jt ⟨tlim, ⟨⟩⟩ _ ⟨rfl, htlim_ub⟩
    dsimp only at htlim_ub
    have hm_box : Unit → EvHeap h0 hp vs0 R m := fun _ => hm
    have hm_c := wl_carve_scr hm
    clear hm
    dsimp only [FullHdr.At] at hm_c
    have hctrl12_len : ctrl_off.toNat + 12 ≤ vs0.scratch_buf.length := by
      rw [hscr_len0]; omega
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm_sav : EvHeap h0 hp vs0 R m := hm_box ()
        -- Rewrite hoisted control words from `vs0.scratch_buf` to canonical `BitVec.ofNat` forms
        have hget : ∀ (k : Nat) (_hk : k ≤ 11),
            vs0.scratch_buf[ctrl_off.toNat + k]'(by omega) =
              vs0.scratch_buf[ctrl_off.toNat + k]?.getD 0#32 := fun k hk => by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hget0 : vs0.scratch_buf[ctrl_off.toNat]'(by omega) =
            BitVec.ofNat 32 occ_bkt := by
          have h0_eq := hctrl0.2.2.2.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0_eq; exact h0_eq
        have hget1 : BitVec.setWidth 64
            (vs0.scratch_buf[ctrl_off.toNat + 1]'(by omega)) =
            BitVec.ofNat 64 bkt_off := by rw [hget 1 (by decide)]; exact hctrl0.2.2.2.2.2.2.2.2.1
        have hget2 : BitVec.setWidth 64
            (vs0.scratch_buf[ctrl_off.toNat + 2]'(by omega)) =
            BitVec.ofNat 64 inq_off := by rw [hget 2 (by decide)]; exact hctrl0.2.2.2.2.2.2.2.2.2.1
        have hget3 : BitVec.setWidth 64
            (vs0.scratch_buf[ctrl_off.toNat + 3]'(by omega)) =
            BitVec.ofNat 64 q_off := by rw [hget 3 (by decide)]; exact hctrl0.2.2.2.2.2.2.2.2.2.2.1
        have hget6 : BitVec.setWidth 64
            (vs0.scratch_buf[ctrl_off.toNat + 6]'(by omega)) =
            BitVec.ofNat 64 ht_off := by
          rw [hget 6 (by decide)]; exact hctrl0.2.2.2.2.2.2.2.2.2.2.2.1
        have hget7 : BitVec.setWidth 64
            (vs0.scratch_buf[ctrl_off.toNat + 7]'(by omega)) =
            BitVec.ofNat 64 ht_sz := by
          rw [hget 7 (by decide)]; exact hctrl0.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hget9 : BitVec.setWidth 64
            (vs0.scratch_buf[ctrl_off.toNat + 9]'(by omega)) =
            BitVec.ofNat 64 tail_off := by
          rw [hget 9 (by decide)]; exact hctrl0.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hget0, hget1, hget2, hget3, hget6, hget7, hget9]
        -- Outer main worklist loop `G01` (`p = (ht_sz, u, tk, rcnt, ep)`)
        let W := h0.max_vars.toNat + occ_bkt + 1
        refine wp_loop_ghost (Ghost := FullHdr × ArrVals)
          (fun (g : FullHdr × ArrVals) (p : Tup Val [i64, i64, i64, i64, i32]) (mb : Mem 64) =>
            let hb := g.1; let vsb := g.2
            0 < p.fst.toNat ∧ p.fst.toNat < 2 ^ 30 ∧
            ht_off + p.fst.toNat ≤ h0.scratch_cap.toNat ∧
            p.snd.snd.fst.toNat ≤ tlim.toNat + 1 ∧
            CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb ∧
            CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
            CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 ∧
            CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
              occ_bkt bkt_off tail_off inq_off q_off ht_off p.fst.toNat ∧
            CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
              vsb.scratch_buf g_len.toNat ht_off p.fst.toNat ∧
            (hb.inconsistent = 0#64 ∧ p.snd.snd.fst.toNat < tlim.toNat →
              CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                vsb.scratch_buf) ∧
            EvHeap hb hp vsb R mb)
          (fun g p _ =>
            (tlim.toNat - p.snd.snd.fst.toNat) * W +
              (g.1.trail_end.toNat - p.snd.fst.toNat) +
              (g.2.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat)
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨(h0, vs0), by rw [hctrl0.2.2.1]; exact hht_pos0,
                by rw [hctrl0.2.2.1]; exact hht_ub0,
                by rw [hctrl0.2.2.1]; exact hht_hi0,
                by simp, hc0, hclr0, hseq0,
                by rw [hctrl0.2.2.1]; exact hlay0,
                by rw [hctrl0.2.2.1]; exact hht0,
                fun _ => hocc0, hm_sav⟩
        · rintro J ⟨hb, vsb⟩ ⟨ht_sz_b, u, tk, rcnt, ep, ⟨⟩⟩ mb
            ⟨hht_pos, hht_ub, hht_hi, htk_hi, hcb, hclrb, hseqb, hlayb, hhtb, hoccb, hmb⟩ hstep
          dsimp only at hht_pos hht_ub hht_hi htk_hi hcb hclrb hseqb hlayb hhtb hoccb hmb
          -- Exit join `Js_1` (`G02`)
          refine wp_join_group
            (fun (_p : Tup Val []) me =>
              ∃ he vse,
                CongCoreState F0 F_cur congEvalGateArrs h0 he vs0 vse ∧
                CongLitMarksClear he.max_vars.toNat vse.lit_mark ∧
                EvHeap he hp vse R me)
            ?_ ?_
          · rintro _Js1 ⟨⟩ me ⟨he, vse, hce, hclre, hme⟩
            exact wl_exit_ret_wp hce hclre hme hQ
          · intro Js1 hJ1
            -- Body join `Js_2` (`G04`)
            refine wp_join_group
              (fun (_p : Tup Val []) m_b => mb = m_b ∧
                (u.toNat < hb.trail_end.toNat ∨
                  0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat))
              ?_ ?_
            · rintro _Js2 ⟨⟩ _ ⟨rfl, hhas_work⟩
              have hmb_box : Unit → EvHeap hb hp vsb R mb := fun _ => hmb
              dsimp only [FullHdr.At, EvHeap] at hmb
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i h_inc
                    have hinc0 : hb.inconsistent = 0#64 := by simpa using h_inc
                    have htk_lt : tk.toNat < tlim.toNat := by simpa using hc
                    have hocc_ok := hoccb ⟨hinc0, htk_lt⟩
                    have hscr_ptr : h0.scratch_buf = hb.scratch_buf :=
                      (wl_scr_congr hcb.hdr.1).symm
                    have hval_ptr : h0.values = hb.values := (wl_vals_congr hcb.hdr.1).symm
                    have htrl_ptr : h0.trail = hb.trail :=
                      (congrArg FullHdrCfg.trail hcb.hdr.cfg).symm
                    have hrep_ptr : h0.repr = hb.repr :=
                      (congrArg FullHdrCfg.repr hcb.hdr.cfg).symm
                    have hscap_eq : h0.scratch_cap = hb.scratch_cap :=
                      (wl_scap_congr hcb.hdr.1).symm
                    have hsc_lt_b : hb.scratch_cap.toNat < dimacsBound :=
                      hcb.core.caps.scratch_cap_lt
                    have hscr_len_b : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
                      hcb.arr_lens .scratch_buf (by decide)
                    have hval_len_b : vsb.values.length = 2 * hb.max_vars.toNat :=
                      hcb.arr_lens .values (by decide)
                    have htrl_len_b : vsb.trail.length = hb.max_vars.toNat :=
                      hcb.arr_lens .trail (by decide)
                    have hmv_eq : hb.max_vars = h0.max_vars :=
                      congrArg FullHdrCfg.max_vars hcb.hdr.cfg
                    -- Join `Js_3` (`G05`: `(u', lit, is_unit, rep)`)
                    refine wp_join_group
                      (fun (p5 : Tup Val [i64, i32, .bool, i32]) mc =>
                        ∃ vsc,
                          (hb.trail_end.toNat - p5.fst.toNat) +
                            (vsc.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
                          (hb.trail_end.toNat - u.toNat) +
                            (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat ∧
                          p5.snd.fst.toNat < 2 * hb.cur_vars.toNat ∧
                          p5.snd.snd.snd.fst.toNat < 2 * hb.cur_vars.toNat ∧
                          (p5.snd.snd.fst = false →
                            LitEquiv (cnfOfClauses F_cur) p5.snd.fst.toNat
                              p5.snd.snd.snd.fst.toNat) ∧
                          CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsc ∧
                          CongLitMarksClear hb.max_vars.toNat vsc.lit_mark ∧
                          CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat
                            vsc.scratch_buf g_len.toNat 0 ∧
                          CongCtrlLayout hb vsc.scratch_buf g_len.toNat ctrl_off.toNat
                            occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_b.toNat ∧
                          CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsc.scratch_buf
                            vsc.scratch_buf g_len.toNat ht_off ht_sz_b.toNat ∧
                          CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off
                            tail_off vsc.scratch_buf ∧
                          EvHeap hb hp vsc R mc)
                      ?_ ?_
                    · rintro _Js3 ⟨u', lit', is_unit', rep', ⟨⟩⟩ mc
                        ⟨vsc, hdec_c, hlit_lt, hrep_lt, hrep_eq, hcc, hclrc, hseqc, hlayc, hhtc,
                          hoccc, hmc⟩
                      dsimp only at hdec_c hlit_lt hrep_lt hrep_eq
                      refine wl_mrg_flipLoop_wp Γ hEval hg_pos hg_le hht_pos hht_ub hht_ge0 hht_hi
                        hctrl_lt0 htlim_ub (Nat.le_of_lt htk_lt) hlit_lt hrep_lt hrep_eq hcc hclrc
                        hseqc hlayc hhtc (fun _ => hoccc) hmc hUnsatRet ?_
                      intro p10 hd vsd md h1 h2 h3 h4 h5 h6 _ _ h9 h10 h11 h12 h13 h14 h15
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨(hd, vsd), ⟨h1, h2, h3, h5, h9, h10, h11, h12, h13, h14, h15⟩,
                            ?_⟩
                          have hte_d : hd.trail_end.toNat ≤ h0.max_vars.toNat := by
                            have h1' := h9.core.bounds.trail_end_le
                            have h2' := h9.core.bounds.cur_vars_le
                            have hmv_d : hd.max_vars = h0.max_vars :=
                              congrArg FullHdrCfg.max_vars h9.hdr.cfg
                            rw [hmv_d] at h2'; omega
                          have hq_d : (vsd.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat ≤
                              occ_bkt := h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          refine wl_mrg_meas_dec rfl htk_lt h4 ?_ hte_d hq_d
                          rcases Nat.lt_or_eq_of_le h4 with hlt_tk | heq_tk
                          · exact Or.inl hlt_tk
                          · have htk_e : p10.snd.fst = tk := BitVec.eq_of_toNat_eq heq_tk.symm
                            right
                            rw [(h6 htk_e).1, (h6 htk_e).2]
                            exact hdec_c
                    · intro Js3 hJ3
                      have hmb_c := wl_carve_scr_vals_trl (hmb_box ())
                      clear hmb
                      dsimp only [FullHdr.At] at hmb_c
                      rw [hscr_ptr, hval_ptr, htrl_ptr]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            -- `u < hb.trail_end`: pop unit from trail
                            have hu_lt : u.toNat < hb.trail_end.toNat := by simpa using hc
                            have hte_le : hb.trail_end.toNat ≤ hb.cur_vars.toNat :=
                              hcb.core.bounds.trail_end_le
                            have hcv_le : hb.cur_vars.toNat ≤ hb.max_vars.toNat :=
                              hcb.core.bounds.cur_vars_le
                            have hu_trl_lt : u.toNat < vsb.trail.length := by omega
                            have hlit_t : (vsb.trail[u.toNat]'hu_trl_lt).toNat <
                                2 * hb.cur_vars.toNat := by
                              have := hcb.core.witness.trail_lits_lt u.toNat hu_lt
                              rwa [List.getElem?_eq_getElem hu_trl_lt, Option.getD_some] at this
                            have hu1 : (u + 1).toNat = u.toNat + 1 := by
                              have : hb.max_vars.toNat < 2 * dimacsBound :=
                                hcb.core.bounds.max_vars_lt
                              unfold dimacsBound at this; bv_alg
                            have hcv_pos : 0 < 2 * hb.cur_vars.toNat := by omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨vsb, by rw [hu1]; omega,
                                  hlit_t, by simp [hcv_pos], (fun h => by cases h),
                                  hcb, hclrb, hseqb, hlayb, hhtb, hocc_ok, hmb_box ()⟩
                        · ftactic =>
                            -- `u ≥ hb.trail_end`: pop literal from queue
                            have hu_ge : hb.trail_end.toNat ≤ u.toNat := by
                              have : ¬ u.toNat < hb.trail_end.toNat := by simpa using hc
                              omega
                            have hql_pos : 0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD
                                0#32).toNat := hhas_work.resolve_left (by omega)
                            have hpop_q := congCtrlLayout_pop_q hlayb hscr_len_b hql_pos
                            have hctrl_b := wl_ctrl_eqs hsc_lt_b hscr_len_b hlayb
                            have hlayb_u := hlayb
                            rcases hlayb_u with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                              hcq_b, hqi_b, hit_b, htb_b, hbh_b, hhc_b, hqh_lt, hql_le, _⟩
                            have h4_lt : ctrl_off.toNat + 4 < vsb.scratch_buf.length := by omega
                            have h5_lt : ctrl_off.toNat + 5 < vsb.scratch_buf.length := by omega
                            let qh := vsb.scratch_buf[ctrl_off.toNat + 4]'h4_lt
                            let ql := vsb.scratch_buf[ctrl_off.toNat + 5]'h5_lt
                            have hqh_eq : qh = vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32 := by
                              dsimp only [qh]; rw [List.getElem?_eq_getElem h4_lt, Option.getD_some]
                            have hql_eq : ql = vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32 := by
                              dsimp only [ql]; rw [List.getElem?_eq_getElem h5_lt, Option.getD_some]
                            have hq_idx_lt : q_off + qh.toNat < vsb.scratch_buf.length := by
                              rw [hqh_eq]; omega
                            let qlit := vsb.scratch_buf[q_off + qh.toNat]'hq_idx_lt
                            have hqlit_eq : qlit =
                                vsb.scratch_buf[q_off + qh.toNat]?.getD 0#32 := by
                              dsimp only [qlit]
                              rw [List.getElem?_eq_getElem hq_idx_lt, Option.getD_some]
                            have hqlit_lt : qlit.toNat < 2 * hb.cur_vars.toNat := by
                              rw [hqlit_eq, hqh_eq]; exact hpop_q.1
                            have hcv_le : hb.cur_vars.toNat ≤ hb.max_vars.toNat :=
                              hcb.core.bounds.cur_vars_le
                            have hval_idx_lt : qlit.toNat < vsb.values.length := by omega
                            let tv := qlit >>> 1#32
                            let widx := inq_off + (tv >>> 5#32).toNat
                            have hwidx_lt : widx < inq_off + congInqWords hb.cur_vars.toNat := by
                              dsimp only [widx, tv]; rw [hqlit_eq, hqh_eq]; exact hpop_q.2.2.1
                            have hwidx_scr : widx < vsb.scratch_buf.length := by omega
                            let nqh := (qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
                            let mask := ~~~(1#32 <<< (tv &&& 31#32))
                            let scr_q := ((vsb.scratch_buf.set (ctrl_off.toNat + 4) nqh).set
                              (ctrl_off.toNat + 5) (ql - 1#32)).set
                              widx (vsb.scratch_buf[widx]?.getD 0#32 &&& mask)
                            have hscrq_eq : scr_q =
                                ((vsb.scratch_buf.set (ctrl_off.toNat + 4)
                                    ((vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32 + 1#32) &&&
                                      (BitVec.ofNat 32 occ_bkt - 1#32))).set
                                  (ctrl_off.toNat + 5)
                                  (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32 - 1#32)).set
                                  (inq_off +
                                    (((vsb.scratch_buf[q_off +
                                      (vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32).toNat]?.getD
                                        0#32 >>> 1) >>> 5).toNat))
                                  (vsb.scratch_buf[inq_off +
                                    (((vsb.scratch_buf[q_off +
                                      (vsb.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32).toNat]?.getD
                                        0#32 >>> 1) >>> 5).toNat)]?.getD 0#32 &&&
                                    ~~~(1#32 <<<
                                      ((vsb.scratch_buf[q_off +
                                        (vsb.scratch_buf[ctrl_off.toNat + 4]?.getD
                                          0#32).toNat]?.getD 0#32 >>> 1) &&& 31#32))) := by
                              simp only [scr_q, nqh, mask, widx, tv, hqlit_eq, hqh_eq, hql_eq]; rfl
                            have hwidx_div : inq_off + qlit.toNat / 2 / 32 = widx := by
                              dsimp only [widx, tv]
                              have h1 : (qlit >>> 1#32).toNat = qlit.toNat / 2 := by
                                change (qlit >>> 1).toNat = qlit.toNat / 2
                                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                              have h2 : ((qlit >>> 1#32) >>> 5#32).toNat =
                                  (qlit >>> 1#32).toNat / 32 := by
                                change ((qlit >>> 1#32) >>> 5).toNat = (qlit >>> 1#32).toNat / 32
                                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                              rw [h2, h1]
                            dsimp only [qlit, qh] at hwidx_div
                            have hpk3_build : ∀ (pk1 pk2 pk3 : List (BitVec 32))
                                (h1 : pk1 = vsb.scratch_buf.set (ctrl_off.toNat + 4)
                                  ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)))
                                (h2 : pk2 = pk1.set (ctrl_off.toNat + 5) (ql - 1#32)),
                                pk3 = pk2.set (inq_off + qlit.toNat / 2 / 32)
                                  (pk2[inq_off + qlit.toNat / 2 / 32]'(by
                                    rw [h2, h1, List.length_set, List.length_set, hwidx_div]
                                    exact hwidx_scr) &&&
                                    ~~~(1#32 <<< ((qlit >>> 1 &&& 31#32).toNat % 32))) →
                                pk3 = scr_q := by
                              intro pk1 pk2 pk3 h1 h2 h3
                              have hwidx_d : inq_off + qlit.toNat / 2 / 32 = widx := hwidx_div
                              have hne_w : ((vsb.scratch_buf.set (ctrl_off.toNat + 4)
                                  nqh).set (ctrl_off.toNat + 5) (ql - 1#32))[widx]'(by
                                    simp [hscr_len_b]; omega) =
                                  vsb.scratch_buf[widx]?.getD 0#32 := by
                                have ha1 : ((vsb.scratch_buf.set (ctrl_off.toNat + 4) nqh).set
                                    (ctrl_off.toNat + 5) (ql - 1#32))[widx]? =
                                    vsb.scratch_buf[widx]? := by
                                  rw [List.getElem?_set_ne (by omega),
                                    List.getElem?_set_ne (by omega)]
                                rw [List.getElem?_eq_getElem (by simp [hscr_len_b]; omega)] at ha1
                                rw [← ha1, Option.getD_some]
                              rw [h3]; dsimp only [scr_q, tv, mask]
                              simp only [h2, h1, hwidx_d]
                              change ((vsb.scratch_buf.set (ctrl_off.toNat + 4) nqh).set
                                (ctrl_off.toNat + 5) (ql - 1#32)).set widx
                                (((vsb.scratch_buf.set (ctrl_off.toNat + 4) nqh).set
                                  (ctrl_off.toNat + 5) (ql - 1#32))[widx]'(by
                                    simp [hscr_len_b]; omega) &&&
                                  ~~~(1#32 <<< ((qlit >>> 1#32 &&& 31#32).toNat % 32))) = _
                              rw [hne_w]
                              congr 3
                              rw [Nat.mod_eq_of_lt (by
                                rw [BitVec.toNat_and]
                                have hle : (qlit >>> 1#32).toNat &&& 31 ≤ 31 := Nat.and_le_right
                                exact Nat.lt_of_le_of_lt hle (by decide))]; rfl
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ _ m_q pk3 pk3_h _ hm_q
                                  have hpk3 := hpk3_build pk1 pk2 pk3
                                    (by simpa [hctrl_b.2.2.2.2.2.2.1] using pk1_h)
                                    (by simpa using pk2_h)
                                    (by simpa [hctrl_b.2.2.2.2.2.1] using pk3_h)
                                  rw [hpk3, hscrq_eq] at hm_q
                                  obtain ⟨hq5_d, hcq_st, hclr_q, hseq_q, hlay_q, hht_q, hocc_q,
                                    hm_qp⟩ := wl_mrg_popQ_state (m_q := m_q) hg_le hql_pos hcb
                                      hclrb hseqb hlayb hhtb hocc_ok
                                      (by dsimp only; framecalc using hm_q)
                                  have hte_b : hb.trail_end.toNat ≤ h0.max_vars.toNat := by
                                    have h1' := hcb.core.bounds.trail_end_le
                                    have h2' := hcb.core.bounds.cur_vars_le
                                    rw [hmv_eq] at h2'; omega
                                  have hq_q :=
                                    hlay_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                  exact ⟨(hb, _),
                                    ⟨hht_pos, hht_ub, hht_hi, htk_hi, hcq_st, hclr_q, hseq_q,
                                      hlay_q, hht_q, fun _ => hocc_q, hm_qp⟩,
                                    wl_mrg_meas_dec rfl htk_lt (Nat.le_refl _)
                                      (Or.inr (Nat.add_lt_add_left hq5_d _)) hte_b hq_q⟩
                              · ftactic =>
                                  rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ _ m_q pk3 pk3_h _ hm_q
                                  have hpk3 := hpk3_build pk1 pk2 pk3
                                    (by simpa [hctrl_b.2.2.2.2.2.2.1] using pk1_h)
                                    (by simpa using pk2_h)
                                    (by simpa [hctrl_b.2.2.2.2.2.1] using pk3_h)
                                  rw [hpk3, hscrq_eq] at hm_q
                                  obtain ⟨hq5_d, hcq_st, hclr_q, hseq_q, hlay_q, hht_q, hocc_q,
                                    hm_qp⟩ := wl_mrg_popQ_state (m_q := m_q) hg_le hql_pos hcb
                                      hclrb hseqb hlayb hhtb hocc_ok
                                      (by dsimp only; framecalc using hm_q)
                                  have hm_rep := wl_carve_repr hm_qp
                                  rw [hrep_ptr]
                                  refine wp_call_of_spec _ _ ?_
                                  dsimp only [vals, Arg.val]; apply hFind
                                  refine ⟨F_cur, 2 * hb.cur_vars.toNat, _,
                                    (Eq (hb.At hp) ⋆ ArrSet hb (congEvalGateArrs.filter
                                      (· ≠ .repr)) _ ⋆ R),
                                    hcq_st.repr_inv, hqlit_lt, hm_rep, ?_⟩
                                  intro rep repr' mf hrl' hrep' _ hrep_lt' hrep_eq' hmf_r
                                  have hmf_p := wl_pack_set_repr hmf_r
                                  obtain ⟨hsb_r, hcf, hclr_f⟩ :=
                                    wl_mrg_repr_set_state hcq_st hclr_q hrl' hrep'
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ⟨_, by rw [hsb_r]; omega,
                                        hqlit_lt, hrep_lt', fun _ => hrep_eq', hcf, hclr_f,
                                        hsb_r ▸ hseq_q, hsb_r ▸ hlay_q, hsb_r ▸ hht_q,
                                        hsb_r ▸ hocc_q, hmf_p⟩
                · ftactic => exact ⟨hb, vsb, hcb, hclrb, hmb_box ()⟩
                · ftactic => exact ⟨hb, vsb, hcb, hclrb, hmb_box ()⟩
            · intro Js2 hJ2
              have hmb_box : Unit → EvHeap hb hp vsb R mb := fun _ => hmb
              have hmb_c := wl_carve_scr hmb
              clear hmb
              dsimp only [FullHdr.At] at hmb_c
              have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
              have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
              have hscr_len_b : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
                hcb.arr_lens .scratch_buf (by decide)
              have h5_lt : ctrl_off.toNat + 5 < vsb.scratch_buf.length := by
                rw [hscr_len_b, ← hscap_eq]; omega
              rw [hscr_ptr]
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, Or.inl (by simpa using hc)⟩
                · ftactic =>
                    have hpos : 0 < (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat := by
                      rw [List.getElem?_eq_getElem h5_lt, Option.getD_some]
                      simpa using hc
                    exact ⟨rfl, Or.inr hpos⟩
                · ftactic => exact ⟨hb, vsb, hcb, hclrb, hmb_box ()⟩
  · intro Jt hJt
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, by decide⟩
      · ftactic =>
          have hle : tick_lim.toNat ≤ 2 ^ 63 - 1 := by
            have : ¬ 9223372036854775807 < tick_lim.toNat := by simpa using hc
            omega
          exact ⟨rfl, hle⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
