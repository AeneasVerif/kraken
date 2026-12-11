/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Worklist Extract Phases (`Proofs.Congruence.WorklistPhases`)

Sub-expression FrameCalc V2 WP proofs (`wl_ext_pushs_wp`, `wl_ext_pushBlock_wp`,
`wl_ext_rehash_loop_wp`, `wl_ext_growRehash_wp`) factored out of
`kissat_congruence_worklist_extract_wp`.
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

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

/-! ## 1. FIFO Occurrence Push Loop (`wl_ext_pushsExpr` / `wl_ext_pushs_wp`) -/

@[expose] public def wl_ext_pushsExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (scrPtr : V i64) (occU : V i32) (bkt64 tail64 occEnd g : V i64) (curA : V i32)
    (Jocc : L [i64]) : Expr V L rs :=
  .group (sig := [[i64, i32]]) (fun Js5 => .cons (fun p69 =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p69.snd.fst, (.var curA, ()))⟩ fun p =>
    .jnz (.var p.fst) (
      .let_ ⟨.add i64, (.var g, (.imm 2, ()))⟩ fun p =>
      .let_ ⟨.zext 32 64, (.var p69.snd.fst, ())⟩ fun p70 =>
      .let_ ⟨.add i64, (.var p.fst, (.var p70.fst, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
      .load i32 (.var p.fst) fun ld11 =>
      .let_ ⟨.sub i32, (.var occU, (.imm 1, ()))⟩ fun p =>
      .let_ ⟨.and i32, (.var ld11, (.var p.fst, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p69.fst, (.imm 4, ()))⟩ fun p71 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p71.fst, ()))⟩ fun p72 =>
      .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun p73 =>
      .store (t := i32) (.var p73.fst) (.var p72.fst) (
      .let_ ⟨.add i64, (.var p69.fst, (.imm 1, ()))⟩ fun p74 =>
      .let_ ⟨.mul i64, (.var p74.fst, (.imm 4, ()))⟩ fun p75 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p75.fst, ()))⟩ fun p76 =>
      .store (t := i32) (.var ld11) (.var p76.fst) (
      .let_ ⟨.add i64, (.var p69.fst, (.imm 2, ()))⟩ fun p77 =>
      .let_ ⟨.mul i64, (.var p77.fst, (.imm 4, ()))⟩ fun p78 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p78.fst, ()))⟩ fun p79 =>
      .store (t := i32) (.imm 4294967295) (.var p79.fst) (
      .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p80 =>
      .let_ ⟨.add i64, (.var tail64, (.var p80.fst, ()))⟩ fun p81 =>
      .let_ ⟨.mul i64, (.var p81.fst, (.imm 4, ()))⟩ fun p82 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p82.fst, ()))⟩ fun p83 =>
      .load i32 (.var p83.fst) fun ld12 =>
      .group (sig := [[]]) (fun _Js => .cons (fun _p84 =>
        .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var tail64, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.trunc 64 32, (.var p69.fst, ())⟩ fun p85 =>
        .store (t := i32) (.var p85.fst) (.var p.fst) (
        .let_ ⟨.add i64, (.var p69.fst, (.imm 3, ()))⟩ fun p =>
        .let_ ⟨.add i32, (.var p69.snd.fst, (.imm 1, ()))⟩ fun p86 =>
        .jump Js5.fst (.var p.fst, (.var p86.fst, ())))
      ) .nil) (fun Js =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld12, (.imm 4294967295, ()))⟩ fun p84 =>
        .jnz (.var p84.fst) (
          .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var bkt64, (.var p.fst, ()))⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
          .let_ ⟨.trunc 64 32, (.var p69.fst, ())⟩ fun p85 =>
          .store (t := i32) (.var p85.fst) (.var p.fst) (.jump Js.fst ())
        ) (
          .let_ ⟨.zext 32 64, (.var ld12, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
          .let_ ⟨.trunc 64 32, (.var p69.fst, ())⟩ fun p85 =>
          .store (t := i32) (.var p85.fst) (.var p.fst) (.jump Js.fst ()))))))
    ) (.jump Jocc (.var p69.fst, ()))
  ) .nil) fun Js => .jump Js.fst (.var occEnd, (.imm 0, ()))

public theorem wl_ext_pushs_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {h0 hj : FullHdr} {vs0 vsj : ArrVals} {hp : BitVec 64} {mj : Mem 64}
    {occ_end g : BitVec 64} {cur_a mw1 : BitVec 32}
    {R : Mem 64 → Prop} {Jocc : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc_cap : ctrl_off < h0.scratch_cap.toNat)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p)
    (hg_lt : g.toNat < g_len) (hin_g : CongGateInSeq vsj.scratch_buf g_len g.toNat 0)
    (hst_g1 : vsj.scratch_buf[g.toNat + 1]? = some mw1)
    (har_eq : cur_a.toNat = congGateArity mw1)
    (hocc_fit : occ_end.toNat + cur_a.toNat * 3 ≤ ctrl_off)
    (hoe_lo : g_len ≤ occ_end.toNat) (hoe_m3 : (occ_end.toNat - g_len) % 3 = 0)
    (hokj : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz occ_end.toNat h0 hj vs0 vsj)
    (hmj : EvHeap hj hp vsj R mj)
    (hJocc : ∀ (occ_e' : BitVec 64) me,
      (∃ vse, g_len ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off ∧
        (occ_e'.toNat - g_len) % 3 = 0 ∧
        (∀ idx < g_len, vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
        (∀ a ≠ .scratch_buf, vse a = vsj a) ∧
        vse.scratch_buf[ctrl_off + 10]? = vsj.scratch_buf[ctrl_off + 10]? ∧
        vse.scratch_buf[ctrl_off + 11]? = vsj.scratch_buf[ctrl_off + 11]? ∧
        WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 hj vs0 vse ∧
        EvHeap hj hp vse R me) →
      Jocc (occ_e', ()) me) :
    wp Γ Q X (wl_ext_pushsExpr h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) occ_end g cur_a Jocc) mj := by
  have hsc := hokj.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscp_j := wl_scap_congr hokj.1.hdr.cfg
  unfold wl_ext_pushsExpr
  refine wp_loop_inv
    (Inv := fun (occ_s, s_i, ()) ms => ∃ vss,
      s_i.toNat ≤ cur_a.toNat ∧ g_len ≤ occ_s.toNat ∧
      occ_s.toNat + 3 * (cur_a.toNat - s_i.toNat) ≤ ctrl_off ∧
      (occ_s.toNat - g_len) % 3 = 0 ∧
      (∀ idx < g_len, vss.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
      (∀ a ≠ .scratch_buf, vss a = vsj a) ∧
      vss.scratch_buf[ctrl_off + 10]? = vsj.scratch_buf[ctrl_off + 10]? ∧
      vss.scratch_buf[ctrl_off + 11]? = vsj.scratch_buf[ctrl_off + 11]? ∧
      CongGateInSeq vss.scratch_buf g_len g.toNat 0 ∧
      vss.scratch_buf[g.toNat + 1]? = some mw1 ∧
      WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz occ_s.toNat h0 hj vs0 vss ∧ EvHeap hj hp vss R ms)
    (μ := fun (_, s_i, ()) _ => cur_a.toNat - s_i.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vsj, Nat.zero_le _, hoe_lo, by omega, hoe_m3, fun _ _ => rfl, fun _ _ => rfl,
            rfl, rfl, hin_g, hst_g1, hokj, hmj⟩)
    (fun _ ⟨occ_s, s_i, ⟨⟩⟩ ms
      ⟨vss, hs_le, hoes_lo, hoes_cap, hoes_m3, hpre0_s, hoth_s, hc10_s, hc11_s, hin_gs,
        hg1_s, hok_s, hms⟩ ihs => ?_)
  have ⟨hst_s, _, hlay_s, hseq_s, hht_s, hocc_s⟩ := hok_s
  have hscrl_s : vss.scratch_buf.length = hj.scratch_cap.toNat :=
    hst_s.arr_lens .scratch_buf (by decide)
  have hscp_eq := wl_scap_congr hst_s.hdr.cfg
  have hsc_eq := wl_scr_congr hst_s.hdr.cfg
  have hsc_0 : h0.scratch_cap.toNat < 2 ^ 28 := by rw [← hscp_j]; exact hsc
  have hlay_r := hlay_s
  rcases hlay_r with ⟨_, _, hs_co12, hs_gl, _, _, _, _, _, _, _, _, _, ho_max, _, _,
    hcq, hqi, hit, htb, hbh, hht_cap, _⟩
  unfold congOccBktMax at ho_max
  have hm_scr := wl_carve_scr hms
  rw [hsc_eq] at hm_scr
  clear hms
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs_lt : s_i.toNat < cur_a.toNat := hc
        rename_i m1 pk1 pk1_h _ _ m2 pk2 pk2_h _ _ m3 pk3 pk3_h pk3_len hm3
        have hgat_s := congGateSeqOk_at_of_inSeq hseq_s hin_gs
        have ⟨_, mword, _, _, hg1, _, hbd_g, hst_g, _⟩ := hgat_s
        have hmw : mword = mw1 := Option.some.inj (hg1.symm.trans hg1_s)
        have hsi_st : s_i.toNat < congGateStride mword :=
          Nat.lt_of_lt_of_le (by rw [hmw, ← har_eq]; exact hs_lt) hst_g
        have hg2s_n : (g + 2#64 + BitVec.setWidth 64 s_i).toNat = g.toNat + 2 + s_i.toNat := by
          bv_omega
        have hg2s_arr : (g + 2#64 + BitVec.setWidth 64 s_i).toNat < vss.scratch_buf.length := by
          rw [hg2s_n, hscrl_s, hscp_eq]; omega
        have hg2s_comm : g.toNat + s_i.toNat + 2 = g.toNat + 2 + s_i.toNat := by omega
        have hg2s_arr' : g.toNat + s_i.toNat + 2 < vss.scratch_buf.length := by
          rw [hscrl_s, hscp_eq]; omega
        let raw_r := vss.scratch_buf[(g + 2#64 + BitVec.setWidth 64 s_i).toNat]'hg2s_arr
        have hraw_eq : vss.scratch_buf[g.toNat + s_i.toNat + 2]'hg2s_arr' = raw_r :=
          wl_getElem_congr (hg2s_comm.trans hg2s_n.symm) hg2s_arr' hg2s_arr
        have hoes1_n : (occ_s + 1#64).toNat = occ_s.toNat + 1 := by bv_omega
        have hoes2_n : (occ_s + 2#64).toNat = occ_s.toNat + 2 := by bv_omega
        have hoes3_n : (occ_s + 3#64).toNat = occ_s.toNat + 3 := by bv_omega
        have hs1_n : (s_i + 1#32).toNat = s_i.toNat + 1 := by bv_omega
        have hgn_32 : (BitVec.setWidth 32 g).toNat = g.toNat := by bv_omega
        have hoe_32 : (BitVec.setWidth 32 occ_s).toNat = occ_s.toNat := by
          rw [← hscp_j] at hc_cap; bv_omega
        let bs := raw_r &&& (BitVec.ofNat 32 occ_bkt - 1#32)
        have hbs_lt : bs.toNat < occ_bkt := by
          dsimp only [bs]
          rw [cong_and_sub1_u32_eq_mod ⟨hopow.choose, hopow.choose_spec.1,
            Nat.le_trans hopow.choose_spec.2.1 (by omega), hopow.choose_spec.2.2⟩]
          exact Nat.mod_lt _ ho_pos
        have hbs_n : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 bs).toNat =
            bkt_off + bs.toNat := by bv_omega
        have htl_n : (BitVec.ofNat 64 tail_off + BitVec.setWidth 64 bs).toNat =
            tail_off + bs.toNat := by bv_omega
        have hsc_s : hj.scratch_cap.toNat < dimacsBound := by
          rw [hscp_eq, ← hscp_j]; exact hsc
        have hpres := wl_push_fresh_pres (gn := BitVec.setWidth 32 g) (raw_r := raw_r)
          hsc_s hlay_s hscrl_s hseq_s hht_s hocc_s (by omega) hbs_lt
          (by rw [hgn_32]; exact hg_lt) (by rw [hgn_32]; exact hin_gs)
        let scr1 := ((vss.scratch_buf.set occ_s.toNat (BitVec.setWidth 32 g)).set
          (occ_s.toNat + 1) raw_r).set (occ_s.toNat + 2) 0xFFFFFFFF#32
        have hpt_idx : tail_off + bs.toNat < vss.scratch_buf.length := by rw [hscrl_s]; omega
        have hpt_eq : scr1[tail_off + bs.toNat]? = vss.scratch_buf[tail_off + bs.toNat]? := by
          dsimp only [scr1]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]
        let pt := vss.scratch_buf[tail_off + bs.toNat]?.getD 0xFFFFFFFF#32
        let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bs.toNat)
          (BitVec.ofNat 32 occ_s.toNat) else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 occ_s.toNat)
        have hscr1_len : scr1.length = hj.scratch_cap.toNat := by simp [scr1, hscrl_s]
        have hscr2_len : scr2.length = hj.scratch_cap.toNat := by
          dsimp only [scr2]; split <;> simp [hscr1_len]
        have hpt_off := hpres.1
        have hpre_scr2 : ∀ idx < g_len, scr2[idx]? = vss.scratch_buf[idx]? := fun idx hi => by
          dsimp only [scr2, scr1]
          split
          · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          · rename_i hne_pt
            have hpo := hpt_off hne_pt
            have hpo1 : g_len ≤ pt.toNat := hpo.1
            have hpo2 : pt.toNat + 2 < occ_s.toNat := hpo.2.1
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)]
        have hc10_2 : scr2[ctrl_off + 10]? = vss.scratch_buf[ctrl_off + 10]? := by
          dsimp only [scr2, scr1]
          split
          · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          · rename_i hne_pt
            have hpo := hpt_off hne_pt
            have hpo2 : pt.toNat + 2 < occ_s.toNat := hpo.2.1
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)]
        have hc11_2 : scr2[ctrl_off + 11]? = vss.scratch_buf[ctrl_off + 11]? := by
          dsimp only [scr2, scr1]
          split
          · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          · rename_i hne_pt
            have hpo := hpt_off hne_pt
            have hpo2 : pt.toNat + 2 < occ_s.toNat := hpo.2.1
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)]
        have hm_scr1 : (Eq (hj.toBytes.At hp) ⋆ (array (t := i32) h0.scratch_buf scr1 ⋆
            (ArrSet hj (congEvalGateArrs.filter fun x => ¬x = .scratch_buf) vss ⋆ R))) m3 := by
          rw [pk3_h, pk2_h, pk1_h, hraw_eq,
            show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl] at hm3
          dsimp only [scr1]; exact hm3
        have hbs_nat_eq : ∀ (hinner : g.toNat + s_i.toNat + 2 < vss.scratch_buf.length),
            (vss.scratch_buf[g.toNat + s_i.toNat + 2]'hinner).toNat &&&
              (occ_bkt - 1) = bs.toNat := by
          intro hinner
          rw [wl_getElem_congr rfl hinner hg2s_arr', hraw_eq]
          have hsub : (BitVec.ofNat 32 occ_bkt - 1#32).toNat = occ_bkt - 1 := by bv_omega
          change raw_r.toNat &&& (occ_bkt - 1) = (raw_r &&& (BitVec.ofNat 32 occ_bkt - 1#32)).toNat
          rw [BitVec.toNat_and, hsub]
        have hld12_idx_eq :
            (BitVec.ofNat 64 tail_off + BitVec.setWidth 64
              ((vss.scratch_buf[g.toNat + s_i.toNat + 2]'hg2s_arr') &&&
                BitVec.ofNat 32 occ_bkt - 1#32)).toNat = tail_off + bs.toNat := by
          rw [hraw_eq]
          exact htl_n
        have hld12_lt : (BitVec.ofNat 64 tail_off + BitVec.setWidth 64
            ((vss.scratch_buf[g.toNat + s_i.toNat + 2]'hg2s_arr') &&&
              BitVec.ofNat 32 occ_bkt - 1#32)).toNat < scr1.length := by
          rw [hld12_idx_eq, hscr1_len]; omega
        have hscr1_pt_lt : tail_off + bs.toNat < scr1.length := by rw [hscr1_len]; omega
        have hscr1_pt_val : scr1[tail_off + bs.toNat]'hscr1_pt_lt = pt := by
          dsimp only [pt]
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hscr1_pt_lt, hpt_eq,
            List.getElem?_eq_getElem hpt_idx]
          rfl
        have hget_pt : ∀ (hinner : g.toNat + s_i.toNat + 2 < vss.scratch_buf.length)
            (houter : tail_off + ((vss.scratch_buf[g.toNat + s_i.toNat + 2]'hinner).toNat &&&
              (occ_bkt - 1)) < scr1.length),
            scr1[tail_off + ((vss.scratch_buf[g.toNat + s_i.toNat + 2]'hinner).toNat &&&
              (occ_bkt - 1))]'houter = pt := fun hinner houter =>
          (wl_getElem_congr (by rw [hbs_nat_eq hinner]) houter hscr1_pt_lt).trans hscr1_pt_val
        clear hm3
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun _ m2 => (Eq (hj.At hp) ⋆ array (t := i32) hj.scratch_buf scr2 ⋆
                (ArrSet hj (congEvalGateArrs.filter (· ≠ .scratch_buf)) vss ⋆ R)) m2)
              (fun _ _ m2 hm2 => by
                rw [hsc_eq] at hm2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [show (s_i + 1 : BitVec 32).toNat = s_i.toNat + 1 from hs1_n]; omega
                  · ftactic =>
                      rename_i m_new pk' hpk' _ hm_new
                      let scr' := scr2.set (tail_off + bs.toNat) (BitVec.ofNat 32 occ_s.toNat)
                      have hhm : EvHeap hj hp (vss.set .scratch_buf scr') R m_new := by
                        have hm_p : EvHeap (hj.set_res_sz hj.res_sz) hp
                            (vss.set .scratch_buf scr') R m_new :=
                          wl_pack_set_scr (by
                            dsimp only [FullHdr.At]
                            rw [hpk', hbs_nat_eq,
                              show BitVec.setWidth 32 occ_s = BitVec.ofNat 32 occ_s.toNat by
                                bv_omega] at hm_new
                            rw [wl_set_res_sz_self hj, hsc_eq]
                            framecalc using hm_new)
                        simpa [wl_set_res_sz_self hj] using hm_p
                      have hok_ps := wlStOk_with_scr (rs' := hj.res_sz) hok_s hpres.2.1
                        hpres.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.1 hpres.2.2.2.2.2
                      rw [wl_set_res_sz_self hj] at hok_ps
                      have hpre_ps : ∀ idx < g_len, scr'[idx]? = vss.scratch_buf[idx]? :=
                        fun idx hi => by
                          dsimp only [scr']
                          rw [List.getElem?_set_ne (by omega)]
                          exact hpre_scr2 idx hi
                      have hsb_ps : (vss.set .scratch_buf scr').scratch_buf = scr' :=
                        ArrVals.get_set_self vss .scratch_buf scr'
                      refine ⟨vss.set .scratch_buf scr',
                        by rw [show (s_i + 1 : BitVec 32).toNat = s_i.toNat + 1 from hs1_n]; omega,
                        by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n]
                           omega,
                        by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n,
                             show (s_i + 1 : BitVec 32).toNat = s_i.toNat + 1 from hs1_n]; omega,
                        by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n]
                           omega,
                        fun idx hi => by rw [hsb_ps]; exact (hpre_ps idx hi).trans (hpre0_s idx hi),
                        fun a ha => (ArrVals.get_set_ne vss ha scr').trans (hoth_s a ha),
                        by rw [hsb_ps]; dsimp only [scr']; rw [List.getElem?_set_ne (by omega)]
                           exact hc10_2.trans hc10_s,
                        by rw [hsb_ps]; dsimp only [scr']; rw [List.getElem?_set_ne (by omega)]
                           exact hc11_2.trans hc11_s,
                        hsb_ps ▸ congGateInSeq_frame hpre_ps hin_gs,
                        by rw [hsb_ps]; exact (hpre_ps (g.toNat + 1) (by omega)).trans hg1_s,
                        by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n]
                           exact hok_ps,
                        hhm⟩)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hpt_sent : pt = 0xFFFFFFFF#32 := by
                        rw [hget_pt] at hc; exact hc
                      rename_i m_new pk4 pk4_h _ hm_new
                      have hscr2_eq : scr2 = scr1.set (bkt_off + bs.toNat)
                          (BitVec.ofNat 32 occ_s.toNat) := by simp [scr2, hpt_sent]
                      rw [hscr2_eq]
                      rw [pk4_h, hbs_nat_eq,
                        show BitVec.setWidth 32 occ_s = BitVec.ofNat 32 occ_s.toNat by bv_omega]
                        at hm_new
                      framecalc using hm_new
                  · ftactic =>
                      have hpt_ne : pt ≠ 0xFFFFFFFF#32 := by
                        rw [hget_pt] at hc; exact hc
                      have hpo := hpt_off hpt_ne
                      have hpo2 : pt.toNat + 2 < occ_s.toNat := hpo.2.1
                      have hpt_n : (BitVec.setWidth 64 pt + 2#64).toNat = pt.toNat + 2 := by
                        have : pt.toNat + 2 < h0.scratch_cap.toNat := by omega
                        bv_omega
                      rw [hget_pt]
                      have hstore_lt : (BitVec.setWidth 64 pt + 2#64).toNat < scr1.length := by
                        rw [hpt_n, hscr1_len]; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_new pk4 pk4_h _ hm_new
                          have hscr2_eq : scr2 = scr1.set (pt.toNat + 2)
                              (BitVec.ofNat 32 occ_s.toNat) := by simp [scr2, hpt_ne]
                          have hbs_nat_eq2 : ∀ (hinner : g.toNat + 2 + s_i.toNat <
                              vss.scratch_buf.length),
                              (vss.scratch_buf[g.toNat + 2 + s_i.toNat]'hinner).toNat &&&
                                (occ_bkt - 1) = bs.toNat := fun hinner => by
                            rw [wl_getElem_congr (by omega) hinner hg2s_arr']
                            exact hbs_nat_eq hg2s_arr'
                          rw [hscr2_eq]
                          rw [pk4_h, hbs_nat_eq2,
                            show BitVec.setWidth 32 occ_s = BitVec.ofNat 32 occ_s.toNat by bv_omega]
                            at hm_new
                          dsimp only [pt]
                          framecalc using hm_new)
    · ftactic =>
        rw [← hsc_eq] at hm_scr
        have hm_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
          (by simpa only [arrset_simp] using hm_scr)
        exact ⟨vss, hoes_lo, by omega, hoes_m3, hpre0_s, hoth_s,
          hc10_s, hc11_s, hok_s, hm_pack⟩

/-! ## 2. Conditional Occurrence Push Block (`wl_ext_pushBlockExpr` / `wl_ext_pushBlock_wp`) -/

@[expose] public def wl_ext_pushBlockExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (scrPtr : V i64) (occU : V i32) (bkt64 tail64 ctrlOff occEnd g er : V i64)
    (arity : V i32) (Jocc : L [i64]) : Expr V L rs :=
  .let_ ⟨.and i64, (.var er, (.imm 4, ()))⟩ fun p64 =>
  .let_ ⟨.cmp .ne i64 .bool rfl, (.var p64.fst, (.imm 0, ()))⟩ fun p65 =>
  .jnz (.var p65.fst) (
    .let_ ⟨.zext 32 64, (.var arity, ())⟩ fun p66 =>
    .let_ ⟨.mul i64, (.var p66.fst, (.imm 3, ()))⟩ fun p67 =>
    .let_ ⟨.add i64, (.var occEnd, (.var p67.fst, ()))⟩ fun p68 =>
    .let_ ⟨.cmp .ule i64 .bool rfl, (.var p68.fst, (.var ctrlOff, ()))⟩ fun p =>
    .jnz (.var p.fst) (
      .let_ ⟨.add i64, (.var g, (.imm 1, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
      .load i32 (.var p.fst) fun ld10 =>
      .group (sig := [[i32]]) (fun _Js4 => .cons (fun p =>
        wl_ext_pushsExpr scrPtr occU bkt64 tail64 occEnd g p.fst Jocc) .nil)
      (fun Js =>
        .let_ ⟨.lshr i32, (.var ld10, (.imm 28, ()))⟩ fun p =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.and i32, (.var ld10, (.imm 67108863, ()))⟩ fun p =>
            .jump Js.fst (.var p.fst, ()))
          (.let_ ⟨.and i32, (.var ld10, (.imm 255, ()))⟩ fun p =>
            .jump Js.fst (.var p.fst, ())))
    ) (.jump Jocc (.var occEnd, ()))
  ) (.jump Jocc (.var occEnd, ()))

public theorem wl_ext_pushBlock_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {h0 hj : FullHdr} {vs0 vsj : ArrVals} {hp g_len ctrl_off occ_end g er : BitVec 64}
    {arity mw : BitVec 32} {mj : Mem 64}
    {R : Mem 64 → Prop} {Jocc : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p)
    (hg_lt : g.toNat < g_len.toNat) (hin_gj : CongGateInSeq vsj.scratch_buf g_len.toNat g.toNat 0)
    (har_eq : arity.toNat = congGateArity mw)
    (har_le : congGateArity (vsj.scratch_buf[g.toNat + 1]?.getD 0#32) ≤ congGateArity mw)
    (hoe_lo : g_len.toNat ≤ occ_end.toNat) (hoe_hi : occ_end.toNat ≤ ctrl_off.toNat)
    (hoe_m3 : (occ_end.toNat - g_len.toNat) % 3 = 0)
    (hokj : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz occ_end.toNat h0 hj vs0 vsj)
    (hmj : EvHeap hj hp vsj R mj)
    (hJocc : ∀ (occ_e' : BitVec 64) me,
      (∃ vse, g_len.toNat ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off.toNat ∧
        (occ_e'.toNat - g_len.toNat) % 3 = 0 ∧
        (∀ idx < g_len.toNat, vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
        (∀ a ≠ .scratch_buf, vse a = vsj a) ∧
        vse.scratch_buf[ctrl_off.toNat + 10]? = vsj.scratch_buf[ctrl_off.toNat + 10]? ∧
        vse.scratch_buf[ctrl_off.toNat + 11]? = vsj.scratch_buf[ctrl_off.toNat + 11]? ∧
        WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 hj vs0 vse ∧
        EvHeap hj hp vse R me) →
      Jocc (occ_e', ()) me) :
    wp Γ Q X (wl_ext_pushBlockExpr h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) ctrl_off occ_end g er arity Jocc)
      mj := by
  have hscp_j := wl_scap_congr hokj.1.hdr.cfg
  have hsc_j := wl_scr_congr hokj.1.hdr.cfg
  have hscrl_j : vsj.scratch_buf.length = hj.scratch_cap.toNat :=
    hokj.1.arr_lens .scratch_buf (by decide)
  unfold wl_ext_pushBlockExpr
  have hm_scr := wl_carve_scr hmj
  rw [hsc_j] at hm_scr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hsc := hokj.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
        have hsc0 : h0.scratch_cap.toNat < 2 ^ 28 := by rw [← hscp_j]; exact hsc
        have h32 : arity.toNat < 2 ^ 32 := arity.isLt
        have hfit : occ_end.toNat + arity.toNat * 3 ≤ ctrl_off.toNat := by
          have hlt64 : occ_end.toNat + arity.toNat * 3 < 2 ^ 64 := by omega
          exact (Nat.mod_eq_of_lt hlt64).symm ▸ hc
        have hgat_j := congGateSeqOk_at_of_inSeq hokj.2.2.2.1 hin_gj
        have ⟨_, mw_j, _, _, hscrj_g1, _, hbd_gj, hle_stj, _⟩ := hgat_j
        have hg1_n : (g + 1#64).toNat = g.toNat + 1 := by bv_omega
        have hg1_arr : (g + 1#64).toNat < vsj.scratch_buf.length := by
          rw [hg1_n, hscrl_j, hscp_j]; omega
        have hsj_g1 : vsj.scratch_buf[(g + 1#64).toNat]'hg1_arr = mw_j := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hg1_arr, hg1_n, hscrj_g1]
        have hg1_arr' : g.toNat + 1 < vsj.scratch_buf.length := by rw [← hg1_n]; exact hg1_arr
        have hsj_g1' : vsj.scratch_buf[g.toNat + 1]'hg1_arr' = mw_j := by
          rw [wl_getElem_congr hg1_n.symm hg1_arr' hg1_arr, hsj_g1]
        have hmw_eq : vsj.scratch_buf[g.toNat + 1]?.getD 0#32 = mw_j := by
          rw [hscrj_g1, Option.getD_some]
        have harj_le : congGateArity mw_j ≤ arity.toNat := by
          rw [har_eq]; rw [← hmw_eq]; exact har_le
        rw [← hsc_j] at hm_scr
        have hmj_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
          (by simpa only [arrset_simp] using hm_scr)
        clear hm_scr
        refine wp_join_group
          (fun (cur_a, ()) ma_p => ma_p = mj ∧ cur_a.toNat = congGateArity mw_j ∧
            cur_a.toNat ≤ arity.toNat)
          (fun _ ⟨cur_a, ⟨⟩⟩ ma_p ⟨hma_p, harp_eq, harp_le⟩ => by
            subst hma_p
            exact wl_ext_pushs_wp Γ hc_cap ho_pos hopow hg_lt hin_gj hscrj_g1 harp_eq
              (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 3 harp_le) _) hfit)
              hoe_lo hoe_m3 hokj hmj_pack hJocc)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have ht3 : (mw_j >>> 28) = 3#32 := by simpa [hsj_g1'] using hc
                  rw [hsj_g1']
                  refine ⟨rfl, (congGateArity_of_eq3 ht3).symm, ?_⟩
                  have har_m := (congGateArity_of_eq3 ht3).symm
                  change (mw_j &&& 0x03FFFFFF#32).toNat ≤ arity.toNat
                  rw [har_m]; exact harj_le
              · ftactic =>
                  have hne3 : (mw_j >>> 28) ≠ 3#32 := fun h => hc (by simpa [hsj_g1'] using h)
                  rw [hsj_g1']
                  refine ⟨rfl, (congGateArity_of_ne3 hne3).symm, ?_⟩
                  have har_m := (congGateArity_of_ne3 hne3).symm
                  change (mw_j &&& 0xFF#32).toNat ≤ arity.toNat
                  rw [har_m]; exact harj_le)
    · ftactic =>
        exact ⟨vsj, hoe_lo, hoe_hi, hoe_m3, fun _ _ => rfl, fun _ _ => rfl,
          rfl, rfl, hokj, hmj⟩
    · ftactic =>
        exact ⟨vsj, hoe_lo, hoe_hi, hoe_m3, fun _ _ => rfl, fun _ _ => rfl,
          rfl, rfl, hokj, hmj⟩

/-! ## 3. Rehash Phase (`wl_ext_rehashLoopExpr` / `wl_ext_growRehashExpr`) -/

@[expose] public def wl_ext_rehashLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff newHtSz nextG ctrlOff ticks2 iEnd : V i64)
    (Jreh : L [i64, i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun Js6 => .cons (fun p89 =>
    .group (sig := [[]]) (fun _Js7 => .cons (fun _p90 =>
      .let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
      .store (t := i32) (.imm 4294967295) (.var p.fst) (
      .jump Jreh (.var newHtSz, (.var iEnd, (.var p89.fst, ()))))
    ) .nil) (fun Js =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var p89.snd.fst, (.var nextG, ()))⟩ fun p90 =>
      .jnz (.var p90.fst) (
        .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p91 =>
        .load i64 (.var p91.fst) fun ld12 =>
        .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld12, (.imm 0, ()))⟩ fun p92 =>
        .jnz (.var p92.fst) (
          .let_ ⟨.cmp .ult i64 .bool rfl, (.var p89.fst, (.var tlim, ()))⟩ fun p93 =>
          .jnz (.var p93.fst) (
            .let_ ⟨.add i64, (.var p89.snd.fst, (.imm 1, ()))⟩ fun p94 =>
            .let_ ⟨.mul i64, (.var p94.fst, (.imm 4, ()))⟩ fun p95 =>
            .let_ ⟨.add i64, (.var scrPtr, (.var p95.fst, ()))⟩ fun p96 =>
            .load i32 (.var p96.fst) fun ld =>
            .group (sig := [[i32]]) (fun _Js => .cons (fun p97 =>
              .group (sig := [[i32]]) (fun _Js => .cons (fun p98 =>
                .group (sig := [[i64]]) (fun _Js => .cons (fun p =>
                  .let_ ⟨.add i64, (.var p89.snd.fst, (.imm 2, ()))⟩ fun p99 =>
                  .let_ ⟨.zext 32 64, (.var p98.fst, ())⟩ fun p100 =>
                  .let_ ⟨.add i64, (.var p99.fst, (.var p100.fst, ()))⟩ fun p101 =>
                  .jump Js6.fst (.var p.fst, (.var p101.fst, ()))
                ) .nil) (fun Js =>
                  .let_ ⟨.and i32, (.var ld, (.imm 67108864, ()))⟩ fun p99 =>
                  .let_ ⟨.cmp .eq i32 .bool rfl, (.var p99.fst, (.imm 0, ()))⟩ fun p100 =>
                  .jnz (.var p100.fst) (
                    .let_ ⟨.add i64, (.var p89.fst, (.imm 1, ()))⟩ fun p101 =>
                    .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                      "kissat_congruence_eval_gate"
                      (.var hp, (.var p89.snd.fst, (.var htOff, (.var newHtSz,
                        (.imm 2, (.var ctrlOff, ())))))) fun p =>
                    .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
                    .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                    .jnz (.var p.fst) (.ret (.imm 20, ())) (.jump Js.fst (.var p101.fst, ()))
                  ) (.jump Js.fst (.var p89.fst, ())))
              ) .nil) (fun Js =>
                .let_ ⟨.and i32, (.var ld, (.imm 134217728, ()))⟩ fun p =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                .jnz (.var p.fst) (.jump Js.fst (.imm 3, ())) (.jump Js.fst (.var p97.fst, ())))
            ) .nil) (fun Js =>
              .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun p =>
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
              .jnz (.var p.fst)
                (.let_ ⟨.and i32, (.var ld, (.imm 67108863, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ()))
                (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ())))
          ) (.jump Js.fst ())
        ) (.jump Js.fst ())
      ) (.jump Js.fst ()))
  ) .nil) fun Js => .jump Js.fst (.var ticks2, (.imm 0, ()))

@[expose] public def wl_ext_growRehashExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff htSz nextG ctrlOff occEnd' ticks2 dummy : V i64)
    (Jnext : L [i64, i64, i64, i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun _Js5 => .cons (fun p =>
    .jump Jnext (.var p.fst, (.var p.snd.fst, (.var occEnd', (.var p.snd.snd.fst,
      (.var nextG, ())))))
  ) .nil) fun Js =>
    .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p65 =>
    .load i64 (.var p65.fst) fun ld10 =>
    .let_ ⟨.mul i64, (.var ld10, (.imm 2, ()))⟩ fun p66 =>
    .let_ ⟨.cmp .uge i64 .bool rfl, (.var p66.fst, (.var htSz, ()))⟩ fun p67 =>
    .jnz (.var p67.fst) (
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var htSz, (.imm 8388608, ()))⟩ fun p68 =>
      .jnz (.var p68.fst) (
        .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p69 =>
        .let_ ⟨.shl i64, (.var htSz, (.var p69.fst, ()))⟩ fun p70 =>
        .let_ ⟨.add i64, (.var htOff, (.var p70.fst, ()))⟩ fun p71 =>
        .let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun p72 =>
        .load i64 (.var p72.fst) fun ld11 =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var p71.fst, (.var ld11, ()))⟩ fun p73 =>
        .jnz (.var p73.fst) (
          .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p74 =>
          .let_ ⟨.shl i64, (.var htSz, (.var p74.fst, ()))⟩ fun p75 =>
          .let_ ⟨.add i64, (.var ctrlOff, (.imm 7, ()))⟩ fun p76 =>
          .let_ ⟨.mul i64, (.var p76.fst, (.imm 4, ()))⟩ fun p77 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p77.fst, ()))⟩ fun p78 =>
          .let_ ⟨.trunc 64 32, (.var p75.fst, ())⟩ fun p79 =>
          .store (t := i32) (.var p79.fst) (.var p78.fst) (
          .group (sig := [[i64]]) (fun Js5 => .cons (fun p80 =>
            .let_ ⟨.cmp .ult i64 .bool rfl, (.var p80.fst, (.var p75.fst, ()))⟩ fun p81 =>
            .jnz (.var p81.fst) (
              .let_ ⟨.add i64, (.var htOff, (.var p80.fst, ()))⟩ fun p =>
              .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
              .store (t := i32) (.imm 4294967295) (.var p.fst) (
              .let_ ⟨.add i64, (.var p80.fst, (.imm 1, ()))⟩ fun p =>
              .jump Js5.fst (.var p.fst, ()))
            ) (
              .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p82 =>
              .store (t := i64) (.imm 0) (.var p82.fst) (
              .let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p83 =>
              .let_ ⟨.mul i64, (.var p83.fst, (.imm 4, ()))⟩ fun p84 =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p84.fst, ()))⟩ fun p85 =>
              .store (t := i32) (.imm 4294967294) (.var p85.fst) (
              .let_ ⟨.add i64, (.var ctrlOff, (.imm 11, ()))⟩ fun p86 =>
              .let_ ⟨.mul i64, (.var p86.fst, (.imm 4, ()))⟩ fun p87 =>
              .let_ ⟨.add i64, (.var scrPtr, (.var p87.fst, ()))⟩ fun p88 =>
              .store (t := i32) (.imm 0) (.var p88.fst) (
              wl_ext_rehashLoopExpr hp scrPtr tlim htOff p75.fst nextG ctrlOff ticks2
                p80.fst Js.fst))))
          ) .nil) fun Js => .jump Js.fst (.imm 0, ()))
        ) (.jump Js.fst (.var htSz, (.var dummy, (.var ticks2, ()))))
      ) (.jump Js.fst (.var htSz, (.var dummy, (.var ticks2, ()))))
    ) (.jump Js.fst (.var htSz, (.var dummy, (.var ticks2, ()))))

private theorem wl_inSeq_le {scr : List (BitVec 32)} {g_len t : Nat} :
    ∀ {k}, CongGateInSeq scr g_len t k → k ≤ t
  | _, .here _ => Nat.le_refl _
  | _, .step _ h => Nat.le_trans (by omega) (wl_inSeq_le h)

private theorem wl_inSeq_step_le {scr : List (BitVec 32)} {g_len rg nxt : Nat} :
    ∀ {k}, CongGateInSeq scr g_len rg k → CongGateInSeq scr g_len nxt k → rg < nxt →
      rg + 2 + congGateStride (scr[rg + 1]?.getD 0#32) ≤ nxt
  | _, h1, h2, hlt => by
    cases h1 with
    | here _ =>
      cases h2 with
      | here _ => omega
      | step _ h2' => exact wl_inSeq_le h2'
    | step _ h1' =>
      cases h2 with
      | here _ => have := wl_inSeq_le h1'; omega
      | step _ h2' => exact wl_inSeq_step_le h1' h2' hlt

private theorem wl_ext_rehash_loop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat}
    {h0 h_clr : FullHdr} {vs0 vs_clr : ArrVals}
    {hp next_g ctrl_off tlim new_ht_sz ticks2 i_end : BitVec 64} {m_clr : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jreh : Cont [i64, i64, i64]}
    (hnext_le : next_g.toNat ≤ g_len)
    (hht_pos : 0 < new_ht_sz.toNat) (hht_bnd : new_ht_sz.toNat < 2 ^ 30)
    (hg_ht_le : g_len ≤ ht_off) (hht_cap : ht_off + new_ht_sz.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (ht2_le : ticks2.toNat ≤ tlim.toNat + 1) (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hnext_in : next_g.toNat < g_len → CongGateInSeq vs_clr.scratch_buf g_len next_g.toNat 0)
    (hc10_init : vs_clr.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32)
    (hc11_init : vs_clr.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hok_clr : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off new_ht_sz.toNat occ_end h0 h_clr vs0 vs_clr)
    (hm_clr : EvHeap h_clr hp vs_clr R m_clr)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0 →
      CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz' →
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
        g_len ht_off ht_sz' →
      (∃ occ_end, CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs'.scratch_buf) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJreh : ∀ mb ys,
      (match ys with
        | (ht_sz_b, _ib, ticks_b, ()) => ∃ hb vsb,
          ht_sz_b = new_ht_sz ∧ ticks_b.toNat ≤ tlim.toNat + 1 ∧
          (next_g.toNat < g_len → CongGateInSeq vsb.scratch_buf g_len next_g.toNat 0) ∧
          vsb.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
          vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
          WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
            q_off ht_off new_ht_sz.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb) →
      Jreh ys mb) :
    wp Γ Q X (wl_ext_rehashLoopExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      new_ht_sz next_g ctrl_off ticks2 i_end Jreh) m_clr := by
  have hsc := hok_clr.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  unfold wl_ext_rehashLoopExpr
  refine wp_loop_inv
    (Inv := fun (tk, rg, ()) mg => ∃ hg vsg,
      tk.toNat ≤ tlim.toNat + 1 ∧ rg.toNat ≤ next_g.toNat ∧
      (rg.toNat < next_g.toNat → CongGateInSeq vsg.scratch_buf g_len rg.toNat 0) ∧
      (next_g.toNat < g_len → CongGateInSeq vsg.scratch_buf g_len next_g.toNat 0) ∧
      vsg.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32 ∧
      vsg.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
      WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off new_ht_sz.toNat occ_end h0 hg vs0 vsg ∧ EvHeap hg hp vsg R mg)
    (μ := fun (_, rg, ()) _ => next_g.toNat - rg.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨h_clr, vs_clr, ht2_le, Nat.zero_le _, (fun h => .here (by omega)), hnext_in,
            hc10_init, hc11_init, hok_clr, hm_clr⟩)
    (fun _ ⟨tk, rg, ⟨⟩⟩ mg ⟨hg, vsg, htk_le, hrg_le, hin_rg, hnxt_in, hc10_g, hc11_g, hok_g, hmg⟩
      _ => ?_)
  have hst_g := hok_g.1
  have hscrl_g : vsg.scratch_buf.length = hg.scratch_cap.toNat :=
    hst_g.arr_lens .scratch_buf (by decide)
  have hscp_c := wl_scap_congr hok_clr.1.hdr.cfg
  have hscp_g := wl_scap_congr hst_g.hdr.cfg
  have hsc_g := wl_scr_congr hst_g.hdr.cfg
  have hsc_g0 : hg.scratch_cap.toNat < dimacsBound := by
    rw [hscp_g, ← hscp_c]; exact hsc
  unfold dimacsBound at hsc_g0
  have hc_cap_g : ctrl_off.toNat < hg.scratch_cap.toNat := by
    rw [hscp_g]; exact hc_cap
  have hco10_n : (ctrl_off + 10#64).toNat = ctrl_off.toNat + 10 := by bv_omega
  refine wp_join_group
    (fun _ m_ex => ∃ he vse,
      (next_g.toNat < g_len → CongGateInSeq vse.scratch_buf g_len next_g.toNat 0) ∧
      vse.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32 ∧
      vse.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
      WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off new_ht_sz.toNat occ_end h0 he vs0 vse ∧ EvHeap he hp vse R m_ex)
    (fun _ _ m_ex ⟨he, vse, hnxt_e, _, hc11_e, hoke, hme⟩ => by
      have hsc_e := wl_scr_congr hoke.1.hdr.cfg
      have hscp_e := wl_scap_congr hoke.1.hdr.cfg
      have hsc_e0 : he.scratch_cap.toNat < dimacsBound := by
        rw [hscp_e, ← hscp_c]; exact hsc
      unfold dimacsBound at hsc_e0
      have hco12_e := hoke.2.2.1.2.2.1
      have hgl_e := hoke.2.2.1.2.2.2.1
      have hscrl_e : vse.scratch_buf.length = he.scratch_cap.toNat :=
        hoke.1.arr_lens .scratch_buf (by decide)
      have hco10_e : (ctrl_off + 10#64).toNat < vse.scratch_buf.length := by
        rw [hco10_n, hscrl_e]; omega
      have hpres := wl_set_mode_pres (mval := 0xFFFFFFFF#32) 10 (Or.inl rfl) hoke.2.2.1 hscrl_e
        hoke.2.2.2.1 hoke.2.2.2.2.1 hoke.2.2.2.2.2
      have hm_scr := wl_carve_scr hme
      rw [hsc_e] at hm_scr
      clear hme
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_new pk' hpk' _ hm_new
          let scr' := vse.scratch_buf.set (ctrl_off.toNat + 10) 0xFFFFFFFF#32
          have hm_new' : EvHeap he hp (vse.set .scratch_buf scr') R m_new := by
            have hm_p : EvHeap (he.set_res_sz he.res_sz) hp
                (vse.set .scratch_buf scr') R m_new :=
              wl_pack_set_scr (by
                dsimp only [FullHdr.At]
                rw [wl_set_res_sz_self he, hsc_e]
                rw [hpk', show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl] at hm_new
                framecalc using hm_new)
            simpa [wl_set_res_sz_self he] using hm_p
          have hok' := wlStOk_with_scr (rs' := he.res_sz) hoke hpres.1 hpres.2.1 hpres.2.2.1
            hpres.2.2.2.1 hpres.2.2.2.2
          rw [wl_set_res_sz_self he] at hok'
          have hsb' : (vse.set .scratch_buf scr').scratch_buf = scr' :=
            ArrVals.get_set_self vse .scratch_buf scr'
          have hpre' : ∀ idx < g_len, scr'[idx]? = vse.scratch_buf[idx]? := fun idx hi => by
            dsimp only [scr']; rw [List.getElem?_set_ne (by omega)]
          exact ⟨he, vse.set .scratch_buf scr', rfl,
            htk_le, fun hlt => hsb' ▸ congGateInSeq_frame hpre' (hnxt_e hlt),
            by rw [hsb']; dsimp only [scr']
               rw [List.getElem?_set_self (by rw [hscrl_e]; omega)],
            by rw [hsb']; dsimp only [scr']; rw [List.getElem?_set_ne (by omega)]; exact hc11_e,
            hok', hm_new'⟩)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have htk_lt : tk.toNat < tlim.toNat := hc
            have hrg_lt : rg.toNat < next_g.toNat := by assumption
            have hrg_glt : rg.toNat < g_len := Nat.lt_of_lt_of_le hrg_lt hnext_le
            have hin_g := hin_rg hrg_lt
            have hgat_g := congGateSeqOk_at_of_inSeq hok_g.2.2.2.1 hin_g
            have ⟨_, mw, _, _, hscr_g1, _, hbd_g, hle_st, _⟩ := hgat_g
            have hrg1_n : (rg + 1#64).toNat = rg.toNat + 1 := by bv_omega
            have hrg1_arr : (rg + 1#64).toNat < vsg.scratch_buf.length := by
              rw [hrg1_n, hscrl_g, hscp_g]; omega
            have hsg_g1 : vsg.scratch_buf[(rg + 1#64).toNat]'hrg1_arr = mw := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem hrg1_arr, hrg1_n, hscr_g1]
            have hrg1_arr' : rg.toNat + 1 < vsg.scratch_buf.length := by
              rw [← hrg1_n]; exact hrg1_arr
            have hsg_g1' : vsg.scratch_buf[rg.toNat + 1]'hrg1_arr' = mw := by
              rw [wl_getElem_congr hrg1_n.symm hrg1_arr' hrg1_arr, hsg_g1]
            have hm_scr := wl_carve_scr hmg
            rw [hsc_g] at hm_scr
            clear hmg
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (fun (arity, ()) ma_g => ma_g = mg ∧
                    arity.toNat = congGateArity mw ∧ arity.toNat ≤ g_len)
                  (fun _ ⟨arity, ⟨⟩⟩ ma_g ⟨hma_g, har_eq, har_le⟩ => by
                    subst hma_g
                    refine wp_join_group
                      (fun (stride, ()) ms_g => ms_g = ma_g ∧
                        stride.toNat = congGateStride mw ∧ stride.toNat ≤ g_len)
                      (fun _ ⟨stride, ⟨⟩⟩ ms_g ⟨hms_g, hstr_eq, hstr_le⟩ => by
                        subst hms_g
                        have hng : (rg + 2#64 + BitVec.setWidth 64 stride).toNat =
                            rg.toNat + 2 + stride.toNat := by bv_omega
                        have hm_mw : vsg.scratch_buf[rg.toNat + 1]?.getD 0#32 = mw := by
                          rw [hscr_g1, Option.getD_some]
                        have hrg'_le_g : (rg + 2#64 + BitVec.setWidth 64 stride).toNat ≤ g_len := by
                          rw [hng, hstr_eq]; exact hbd_g
                        have hrg'_le_n : (rg + 2#64 + BitVec.setWidth 64 stride).toNat ≤
                            next_g.toNat := by
                          rw [hng, hstr_eq]
                          rcases Nat.lt_or_eq_of_le hnext_le with hnxt_lt | hnxt_eq
                          · rw [← hm_mw]
                            exact wl_inSeq_step_le hin_g (hnxt_in hnxt_lt) hrg_lt
                          · rw [hnxt_eq]; exact hbd_g
                        refine wp_join_group
                          (fun (tk', ()) mt => ∃ ht vst,
                            tk'.toNat ≤ tlim.toNat + 1 ∧
                            (next_g.toNat < g_len →
                              CongGateInSeq vst.scratch_buf g_len next_g.toNat 0) ∧
                            vst.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFE#32 ∧
                            vst.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
                            CongGateInSeq vst.scratch_buf g_len rg.toNat 0 ∧
                            congGateStride (vst.scratch_buf[rg.toNat + 1]?.getD 0#32) =
                              congGateStride mw ∧
                            WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
                              q_off ht_off new_ht_sz.toNat occ_end h0 ht vs0 vst ∧
                            EvHeap ht hp vst R mt)
                          (fun _ ⟨tk', ⟨⟩⟩ mt
                            ⟨ht, vst, htk'_le, hnxt_t, hc10_t, hc11_t, hin_rt, hstr_t, hok_t,
                              hmt⟩ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [show (rg + 2 + BitVec.setWidth 64 stride) =
                                    rg + 2#64 + BitVec.setWidth 64 stride from rfl, hng, hstr_eq]
                                  exact Nat.sub_lt_sub_left hrg_lt (by omega)
                              · ftactic =>
                                  refine ⟨ht, vst, htk'_le, hrg'_le_n, fun hlt' => ?_, hnxt_t,
                                    hc10_t, hc11_t, hok_t, hmt⟩
                                  exact congGateInSeq_step_prefix (by omega)
                                    (Nat.lt_of_lt_of_le hlt' hnext_le)
                                    (by rw [show (rg + 2 + BitVec.setWidth 64 stride) =
                                      rg + 2#64 + BitVec.setWidth 64 stride from rfl,
                                      hng, hstr_eq, ← hstr_t]) hin_rt)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [← hsc_g] at hm_scr
                                  have hmg_pack := ev_pack_single_heap (a := .scratch_buf)
                                    (by decide) (by simpa only [arrset_simp] using hm_scr)
                                  clear hm_scr
                                  have htk1 : (tk + 1#64).toNat = tk.toNat + 1 := by
                                    have := Nat.lt_of_lt_of_le htk_lt htlim_le; bv_omega
                                  refine wp_call_of_spec _ _ ?_
                                  dsimp only [vals, Arg.val]; apply hEval
                                  refine ⟨congAndArityMax, F0, F_cur, hg, vsg, vsg.scratch_buf,
                                    g_len, occ_bkt, bkt_off, tail_off, inq_off, q_off, R,
                                    Nat.le_refl _, hst_g.arr_lens, hst_g.core, hok_g.2.1,
                                    hst_g.repr_inv, hht_pos, hht_bnd, hrg_glt,
                                    by rw [hho_n]; exact hg_ht_le,
                                    by rw [hho_n, hscp_g]; exact hht_cap,
                                    fun _ _ => rfl, hgat_g, hok_g.2.2.2.1, hin_g,
                                    by rw [hho_n]; exact hok_g.2.2.2.2.1,
                                    by rw [hho_n]; exact hok_g.2.2.1,
                                    fun ⟨h1, h2, _⟩ => by
                                      rw [hc10_g] at h2; simp at h2,
                                    hmg_pack, ?_⟩
                                  intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj
                                    hmcj hexj hdlj hdj hrefsj hreprj _stride0 hprefj hseqj hstrj
                                    _harle hhtj hlayj hctrlj he2u hguj hmj
                                  clear hc
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hctj := hctrlj
                                        rw [hho_n] at hhtj hlayj hctj
                                        have hokj := wlStOk_of_eval hok_g hin_g hcfgj hlenj hcorej
                                          hclrj hcvj hflj harj htpj hmcj hexj hdlj hdj hrefsj hreprj
                                          hprefj hseqj hstrj hhtj hlayj hctj.2.2.2.2.2 hguj
                                        have hstj := hokj.1
                                        exact hQ 20#64 hj vsj new_ht_sz.toNat mj hstj.hdr.cfg
                                          hstj.arr_lens hstj.core hclrj hstj.hdr.cur_vars
                                          hstj.hdr.fuel hstj.hdr.arena_len hstj.hdr.tmp_len
                                          hstj.hdr.min_clr_len hstj.hdr.extend_len
                                          hstj.hdr.delayed_len hstj.hdr.d_eq hstj.arena_refs
                                          hstj.repr_inv hokj.2.2.2.1 hokj.2.2.1 hokj.2.2.2.2.1
                                          ⟨occ_end, hokj.2.2.2.2.2⟩ (Or.inr rfl)
                                          (fun _ => he2u (by assumption)) hstj.glue_used23_eq hmj
                                    · ftactic =>
                                        have hctj := hctrlj
                                        rw [hho_n] at hhtj hlayj hctj
                                        have hokj := wlStOk_of_eval hok_g hin_g hcfgj hlenj hcorej
                                          hclrj hcvj hflj harj htpj hmcj hexj hdlj hdj hrefsj hreprj
                                          hprefj hseqj hstrj hhtj hlayj hctj.2.2.2.2.2 hguj
                                        have hin_gj := congGateInSeq_replace_gate hok_g.2.2.2.1
                                          hin_g hprefj hstrj hin_g
                                        refine ⟨hj, vsj,
                                          by
                                            rw [show (tk + 1 : BitVec 64) = tk + 1#64 from rfl,
                                              htk1]
                                            omega,
                                          fun hlt' => ?_,
                                          by rw [hctj.2.2.2.1, hc10_g],
                                          by rw [hctj.2.2.2.2.1, hc11_g],
                                          hin_gj, by rw [hstrj]; dsimp only [_stride0]; rw [hm_mw],
                                          hokj, hmj⟩
                                        exact congGateInSeq_replace_gate hok_g.2.2.2.1 hin_g hprefj
                                          hstrj (hnxt_in hlt')
                              · ftactic =>
                                  rw [← hsc_g] at hm_scr
                                  have hmg_pack := ev_pack_single_heap (a := .scratch_buf)
                                    (by decide) (by simpa only [arrset_simp] using hm_scr)
                                  exact ⟨hg, vsg, htk_le, hnxt_in, hc10_g, hc11_g, hin_g,
                                    by rw [hm_mw], hok_g, hmg_pack⟩))
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hfl : (mw &&& 0x08000000#32) ≠ 0#32 := by
                                simpa [hsg_g1'] using hc
                              refine ⟨rfl, (congGateStride_of_flag hfl).symm, ?_⟩
                              change 3 ≤ g_len
                              rw [congGateStride_of_flag hfl] at hbd_g; omega
                          · ftactic =>
                              have hnf : (mw &&& 0x08000000#32) = 0#32 := by
                                simpa [hsg_g1'] using hc
                              exact ⟨rfl, by rw [congGateStride_eq_arity hnf]; exact har_eq,
                                har_le⟩))
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have ht3 : (mw >>> 28) = 3#32 := by simpa [hsg_g1'] using hc
                          rw [hsg_g1']
                          refine ⟨rfl, (congGateArity_of_eq3 ht3).symm, ?_⟩
                          have har_m := (congGateArity_of_eq3 ht3).symm
                          change (mw &&& 0x03FFFFFF#32).toNat ≤ g_len
                          rw [har_m]; omega
                      · ftactic =>
                          have hne3 : (mw >>> 28) ≠ 3#32 := fun h =>
                            hc (by simpa [hsg_g1'] using h)
                          rw [hsg_g1']
                          refine ⟨rfl, (congGateArity_of_ne3 hne3).symm, ?_⟩
                          have har_m := (congGateArity_of_ne3 hne3).symm
                          change (mw &&& 0xFF#32).toNat ≤ g_len
                          rw [har_m]; omega)
        · ftactic => exact ⟨hg, vsg, hnxt_in, hc10_g, hc11_g, hok_g, hmg⟩
        · ftactic => exact ⟨hg, vsg, hnxt_in, hc10_g, hc11_g, hok_g, hmg⟩
        · ftactic => exact ⟨hg, vsg, hnxt_in, hc10_g, hc11_g, hok_g, hmg⟩)

public theorem wl_ext_growRehash_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end g_len : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ht_sz_o next_g ctrl_off tlim occ_end' ticks2 dummy : BitVec 64} {ma : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jnext : Cont [i64, i64, i64, i64, i64]}
    (hnext_le : next_g.toNat ≤ g_len)
    (hht_pos : 0 < ht_sz_o.toNat) (hht_bnd : ht_sz_o.toNat < 2 ^ 30)
    (hg_ht_le : g_len ≤ ht_off) (hht_cap : ht_off + ht_sz_o.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (ht2_le : ticks2.toNat ≤ tlim.toNat + 1) (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hnext_in : next_g.toNat < g_len → CongGateInSeq vsa.scratch_buf g_len next_g.toNat 0)
    (hc10_a : vsa.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32)
    (hc11_a : vsa.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hoka : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz_o.toNat occ_end h0 ha vs0 vsa)
    (hma : EvHeap ha hp vsa R ma)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0 →
      CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz' →
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
        g_len ht_off ht_sz' →
      (∃ occ_end, CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs'.scratch_buf) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJnext : ∀ mb ys,
      (match ys with
        | (ht_sz_b, _db, occ_b, ticks_b, ng_b, ()) => ∃ hb vsb,
          0 < ht_sz_b.toNat ∧ ht_sz_b.toNat < 2 ^ 30 ∧
          ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ occ_b = occ_end' ∧
          ticks_b.toNat ≤ tlim.toNat + 1 ∧ ng_b = next_g ∧
          (next_g.toNat < g_len → CongGateInSeq vsb.scratch_buf g_len next_g.toNat 0) ∧
          vsb.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
          vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
          WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
            ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb) →
      Jnext ys mb) :
    wp Γ Q X (wl_ext_growRehashExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      ht_sz_o next_g ctrl_off occ_end' ticks2 dummy Jnext) ma := by
  have hsc := hoka.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscp_a := wl_scap_congr hoka.1.hdr.cfg
  have hsc_a := wl_scr_congr hoka.1.hdr.cfg
  have hscrl_a : vsa.scratch_buf.length = ha.scratch_cap.toNat :=
    hoka.1.arr_lens .scratch_buf (by decide)
  unfold wl_ext_growRehashExpr
  refine wp_join_group
    (fun (ht_sz_b, _ib, ticks_b, ()) mb => ∃ hb vsb,
      0 < ht_sz_b.toNat ∧ ht_sz_b.toNat < 2 ^ 30 ∧
      ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ ticks_b.toNat ≤ tlim.toNat + 1 ∧
      (next_g.toNat < g_len → CongGateInSeq vsb.scratch_buf g_len next_g.toNat 0) ∧
      vsb.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
      vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
      WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb)
    (fun _ ⟨ht_sz_b, _ib, ticks_b, ⟨⟩⟩ mb
      ⟨hb, vsb, hpos_b, hbnd_b, hcap_b, htk_b, hnxt_b, hc10_b, hc11_b, hok_b, hmb⟩ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨hb, vsb, hpos_b, hbnd_b, hcap_b, rfl, htk_b, rfl, hnxt_b, hc10_b,
            hc11_b, hok_b, hmb⟩)
    (fun Js hJs => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt_8m : ht_sz_o.toNat < 8388608 := by assumption
            have hsh_lt : (ht_sz_o <<< 1#64).toNat = 2 * ht_sz_o.toNat :=
              wl_bv64_shl1_lt (by omega)
            have hcap2 : ht_off + (ht_sz_o <<< 1#64).toNat ≤ h0.scratch_cap.toNat := by
              rw [hsh_lt, ← hscp_a]; exact hc
            have hct := wl_do_grow_ctrl hoka.2.2.1 hscrl_a ⟨hlt_8m, hscp_a ▸ hcap2⟩
            have hsc0 : h0.scratch_cap.toNat < 2 ^ 28 := by rw [← hscp_a]; exact hsc
            rcases hoka.2.2.1 with ⟨_, _, ha_co12, ha_gl, _, _, _, _, _, _, _, _, _, _, _, _,
              ha_cq, ha_qi, ha_it, ha_tb, ha_bh, _⟩
            have hc7_n : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 := by bv_omega
            have hc7_arr : (ctrl_off + 7#64).toNat < vsa.scratch_buf.length := by
              rw [hc7_n, hscrl_a]; omega
            have hm_scr := wl_carve_scr hma
            rw [hsc_a] at hm_scr
            clear hma
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m_new pk' hpk' _ hm_new
                let new_sz := ht_sz_o <<< 1#64
                let scr' := vsa.scratch_buf.set (ctrl_off.toNat + 7) (BitVec.setWidth 32 new_sz)
                let vs' := vsa.set .scratch_buf scr'
                have hm' : EvHeap ha hp vs' R m_new := by
                  have hm_p : EvHeap (ha.set_res_sz ha.res_sz) hp vs' R m_new :=
                    wl_pack_set_scr (by
                      dsimp only [FullHdr.At]
                      rw [wl_set_res_sz_self ha, hsc_a]
                      rw [hpk', show (ht_sz_o <<< (1 : Nat)) = new_sz from by simp [new_sz]]
                        at hm_new
                      framecalc using hm_new)
                  simpa [wl_set_res_sz_self ha] using hm_p
                have hno7 : ∀ idx, idx ≠ ctrl_off.toNat + 7 →
                    scr'[idx]? = vsa.scratch_buf[idx]? :=
                  fun idx hne => List.getElem?_set_ne (Ne.symm hne)
                have hpre7 : ∀ idx < g_len, scr'[idx]? = vsa.scratch_buf[idx]? :=
                  fun idx hi => hno7 idx (by omega)
                have hsb' : vs'.scratch_buf = scr' := ArrVals.get_set_self vsa .scratch_buf scr'
                have hoe_hi : occ_end ≤ ctrl_off.toNat := hoka.2.2.2.2.2.2.1
                have hseq' : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat scr'
                    g_len 0 :=
                  congGateSeqOk_frame_slice (fun idx _ hi => hpre7 idx hi) hoka.2.2.2.1
                have hocc' : CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off
                    tail_off scr' :=
                  congOccListsOk_frame hoka.2.2.2.2.2
                    (fun idx hi => hno7 idx (by omega))
                    (fun b _ => hno7 _ (by omega))
                    (fun b _ => hno7 _ (by omega))
                refine wp_loop_inv
                  (Inv := fun (ih, ()) mh => ∃ vsh,
                    ih.toNat ≤ new_sz.toNat ∧
                    (∀ a ≠ .scratch_buf, vsh a = vs' a) ∧
                    vsh.scratch_buf.length = ha.scratch_cap.toNat ∧
                    CongCtrlLayout ha vsh.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off
                      tail_off inq_off q_off ht_off new_sz.toNat ∧
                    CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsh.scratch_buf
                      g_len 0 ∧
                    (∀ k < ih.toNat,
                      vsh.scratch_buf[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
                    CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                      vsh.scratch_buf ∧
                    (next_g.toNat < g_len →
                      CongGateInSeq vsh.scratch_buf g_len next_g.toNat 0) ∧
                    vsh.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
                    vsh.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
                    EvHeap ha hp vsh R mh)
                  (μ := fun (ih, ()) _ => new_sz.toNat - ih.toNat)
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨vs', Nat.zero_le _, fun _ _ => rfl, hsb' ▸ hct.2.2.2.1,
                          hsb' ▸ hct.2.2.2.2, hsb' ▸ hseq',
                          fun _ h => absurd h (Nat.not_lt_zero _), hsb' ▸ hocc',
                          fun h => hsb' ▸ congGateInSeq_frame hpre7 (hnext_in h),
                          by rw [hsb', hno7 _ (by omega)]; exact hc10_a,
                          by rw [hsb', hno7 _ (by omega)]; exact hc11_a, hm'⟩)
                  (fun _ ⟨ih, ⟨⟩⟩ mh ⟨vsh, hih_le, hvsh_eq, hscrl_h, hlay_h, hseq_h, hht_h,
                    hocc_h, hnxt_h, hc10_h, hc11_h, hm_h⟩ _ => by
                    have hm_scr := wl_carve_scr hm_h
                    rw [hsc_a] at hm_scr
                    clear hm_h
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hih_lt : ih.toNat < new_sz.toNat := hsh_lt.symm ▸ hc
                          have hstep := wl_rehash_clear_step (hscp_a ▸ hsc) hlay_h hscrl_h hseq_h
                            hht_h hocc_h hih_lt
                          exact Nat.sub_lt_sub_left hih_lt
                            (by rw [show (ih + 1 : BitVec 64).toNat = ih.toNat + 1 from
                                hstep.2.2.1]; omega)
                      · ftactic =>
                          have hih_lt : ih.toNat < new_sz.toNat := hsh_lt.symm ▸ hc
                          have hstep := wl_rehash_clear_step (hscp_a ▸ hsc) hlay_h hscrl_h hseq_h
                            hht_h hocc_h hih_lt
                          rename_i m_new2 pk' hpk' _ hm_new2
                          let scrh' := vsh.scratch_buf.set (ht_off + ih.toNat) 0xFFFFFFFF#32
                          let vsh' := vsh.set .scratch_buf scrh'
                          have hhm2 : EvHeap ha hp vsh' R m_new2 := by
                            have hm_p : EvHeap (ha.set_res_sz ha.res_sz) hp vsh' R m_new2 :=
                              wl_pack_set_scr (by
                                dsimp only [FullHdr.At]
                                rw [wl_set_res_sz_self ha, hsc_a]
                                rw [hpk', show ih.toNat + ht_off = ht_off + ih.toNat from
                                    Nat.add_comm _ _,
                                  show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl]
                                  at hm_new2
                                framecalc using hm_new2)
                            simpa [wl_set_res_sz_self ha] using hm_p
                          have hsb_h' : vsh'.scratch_buf = scrh' :=
                            ArrVals.get_set_self vsh .scratch_buf scrh'
                          have hno_ht : ∀ idx < ht_off, scrh'[idx]? = vsh.scratch_buf[idx]? :=
                            fun idx hlt => List.getElem?_set_ne (by omega)
                          refine ⟨vsh',
                            by rw [show (ih + 1 : BitVec 64).toNat = ih.toNat + 1 from
                                hstep.2.2.1]; omega,
                            fun a ha_ne => (ArrVals.get_set_ne vsh ha_ne scrh').trans
                              (hvsh_eq a ha_ne),
                            hsb_h' ▸ hstep.2.2.2.1, hsb_h' ▸ hstep.2.2.2.2.1,
                            hsb_h' ▸ hstep.2.2.2.2.2.1,
                            by rw [hsb_h', show (ih + 1 : BitVec 64).toNat = ih.toNat + 1 from
                                hstep.2.2.1]
                               exact hstep.2.2.2.2.2.2.1,
                            hsb_h' ▸ hstep.2.2.2.2.2.2.2,
                            fun h => hsb_h' ▸ congGateInSeq_frame
                              (fun idx hi => hno_ht idx (by omega)) (hnxt_h h),
                            by rw [hsb_h', hno_ht _ (by
                                 rcases hlay_h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
                                   _, _, _, h1, h2, h3, h4, _⟩
                                 omega)]
                               exact hc10_h,
                            by rw [hsb_h', hno_ht _ (by
                                 rcases hlay_h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
                                   _, _, _, h1, h2, h3, h4, _⟩
                                 omega)]
                               exact hc11_h,
                            hhm2⟩
                      · ftactic =>
                          have hsz_n : new_sz.toNat = 2 * ht_sz_o.toNat := hsh_lt
                          have hih_eq : ih.toNat = new_sz.toNat := by omega
                          have hco10_n : (ctrl_off + 10#64).toNat = ctrl_off.toNat + 10 := by
                            bv_omega
                          have hco11_n : (ctrl_off + 11#64).toNat = ctrl_off.toNat + 11 := by
                            bv_omega
                          have hco10_arr : (ctrl_off + 10#64).toNat < vsh.scratch_buf.length := by
                            rw [hco10_n, hscrl_h]; omega
                          have hco11_arr : (ctrl_off + 11#64).toNat <
                              (vsh.scratch_buf.set (ctrl_off + 10#64).toNat
                                0xFFFFFFFE#32).length := by
                            rw [List.length_set, hco11_n, hscrl_h]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i pk1 pk1_h _ _ m_new3 pk2 pk2_h _ hm_new3
                              let h_clr := ha.set_res_sz 0#64
                              let scr_clr := (vsh.scratch_buf.set (ctrl_off.toNat + 10)
                                0xFFFFFFFE#32).set (ctrl_off.toNat + 11) 0#32
                              let vs_clr := vsh.set .scratch_buf scr_clr
                              have hm_clr : EvHeap h_clr hp vs_clr R m_new3 :=
                                wl_pack_set_scr (by
                                  dsimp only [FullHdr.At, h_clr, vs_clr, scr_clr]
                                  rw [pk2_h, pk1_h, ← hco10_n, ← hco11_n,
                                    show (4294967294#32 : BitVec 32) = 0xFFFFFFFE#32 from rfl]
                                    at hm_new3
                                  framecalc using hm_new3)
                              have hht_clr : CongHtInv congAndArityMax F_cur h_clr.cur_vars.toNat
                                  vsh.scratch_buf vsh.scratch_buf g_len ht_off new_sz.toNat := by
                                exact fun k hk => Or.inl (by rw [← hih_eq] at hk; exact hht_h k hk)
                              have hcfg_clr : ha.CfgEq h_clr := rfl
                              have hcv_clr : h_clr.cur_vars = ha.cur_vars := rfl
                              have hlen_clr : ArrLensOk h_clr congEvalGateArrs vs_clr :=
                                fun a hmem => by
                                  by_cases hsa : a = .scratch_buf
                                  · subst hsa
                                    change vs_clr.scratch_buf.length = ha.scratch_cap.toNat
                                    rw [show vs_clr.scratch_buf = scr_clr from
                                      ArrVals.get_set_self vsh .scratch_buf scr_clr,
                                      List.length_set, List.length_set]
                                    exact hscrl_h
                                  · rw [ArrVals.get_set_ne vsh hsa scr_clr, hvsh_eq a hsa,
                                      ArrVals.get_set_ne vsa hsa scr']
                                    exact hoka.1.arr_lens a hmem
                              have hcore_clr := cg_congDenseCore_congr (h' := h_clr) hoka.1.core
                                hcfg_clr hcv_clr rfl rfl rfl rfl hoka.1.core.cur_level_zero rfl rfl
                                hoka.1.core.witness.inconsistent_sound
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .values)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .values (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .values)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .level)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .level (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .level)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .reason)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .reason (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .reason)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .trail)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .trail (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .trail)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .trail_pos)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .trail_pos (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .trail_pos)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .frame_trail)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .frame_trail (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .frame_trail)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .arena)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .arena (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .arena)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .watch_vec)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .watch_vec (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .watch_vec)
                                      vsa (by decide) scr')))
                                ((ArrVals.get_set_ne (a := .scratch_buf) (b := .watch_stk)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .watch_stk (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .watch_stk)
                                      vsa (by decide) scr')))
                              have h_lm_clr : vs_clr.lit_mark = vsa.lit_mark :=
                                (ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .lit_mark (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark)
                                      vsa (by decide) scr'))
                              have hclr_clr : CongLitMarksClear h_clr.max_vars.toNat
                                  vs_clr.lit_mark := by
                                rw [h_lm_clr]; exact hoka.2.1
                              have h_ar_clr : vs_clr.arena = vsa.arena :=
                                (ArrVals.get_set_ne (a := .scratch_buf) (b := .arena)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .arena (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .arena)
                                      vsa (by decide) scr'))
                              have hrefs_clr : arenaClauseRefs vs_clr.arena h_clr.arena_len.toNat =
                                  arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                                rw [h_ar_clr]; exact hoka.1.arena_refs
                              have h_rp_clr : vs_clr.repr = vsa.repr :=
                                (ArrVals.get_set_ne (a := .scratch_buf) (b := .repr)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .repr (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .repr)
                                      vsa (by decide) scr'))
                              have hrepr_clr : CongReprInv F_cur (2 * h_clr.cur_vars.toNat)
                                  vs_clr.repr := by
                                rw [h_rp_clr]; exact hoka.1.repr_inv
                              have h_gu_clr : vs_clr.glue_used = vsa.glue_used :=
                                (ArrVals.get_set_ne (a := .scratch_buf) (b := .glue_used)
                                    vsh (by decide) scr_clr).trans
                                  ((hvsh_eq .glue_used (by decide)).trans
                                    (ArrVals.get_set_ne (a := .scratch_buf) (b := .glue_used)
                                      vsa (by decide) scr'))
                              have hst_clr : CongCoreState F0 F_cur congEvalGateArrs h0 h_clr
                                  vs0 vs_clr :=
                                ⟨hlen_clr, hcore_clr, hoka.1.hdr.trans ⟨hcfg_clr, hcv_clr, rfl, rfl,
                                  rfl, rfl, rfl, rfl, rfl⟩, hrefs_clr, hrepr_clr,
                                  by rw [h_gu_clr]; exact hoka.1.glue_used23_eq⟩
                              have hlay_h0 : CongCtrlLayout h_clr vsh.scratch_buf g_len
                                  ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off
                                  new_sz.toNat := by
                                rcases hlay_h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
                                  a12, a13, a14, a15, a16, a17, a18, a19, a20, rest⟩
                                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
                                  a15, a16, a17, a18, a19, a20, rest⟩
                              have hp10 := wl_set_mode_pres (mval := 0xFFFFFFFE#32) 10 (Or.inl rfl)
                                hlay_h0 hscrl_h hseq_h hht_clr hocc_h
                              have hp11 := wl_set_mode_pres (mval := 0#32) 11 (Or.inr rfl)
                                hp10.2.1 hp10.1 hp10.2.2.1 hp10.2.2.2.1 hp10.2.2.2.2
                              have hsb_clr : vs_clr.scratch_buf = scr_clr :=
                                ArrVals.get_set_self vsh .scratch_buf scr_clr
                              have hok_clr : WlStOk F0 F_cur g_len ctrl_off.toNat occ_bkt bkt_off
                                  tail_off inq_off q_off ht_off new_sz.toNat occ_end h0 h_clr vs0
                                  vs_clr :=
                                ⟨hst_clr, hclr_clr, hsb_clr ▸ hp11.2.1, hsb_clr ▸ hp11.2.2.1,
                                  hsb_clr ▸ hp11.2.2.2.1, hsb_clr ▸ hp11.2.2.2.2⟩
                              have hno_1011 : ∀ idx < g_len,
                                  scr_clr[idx]? = vsh.scratch_buf[idx]? :=
                                fun idx hi => by
                                  dsimp only [scr_clr]
                                  rw [List.getElem?_set_ne (by omega),
                                    List.getElem?_set_ne (by omega)]
                              have hc10_clr : vs_clr.scratch_buf[ctrl_off.toNat + 10]? =
                                  some 0xFFFFFFFE#32 := by
                                rw [hsb_clr]; dsimp only [scr_clr]
                                rw [List.getElem?_set_ne (by omega),
                                  List.getElem?_set_self (by rw [hscrl_h, hscp_a]; omega)]
                              have hc11_clr : vs_clr.scratch_buf[ctrl_off.toNat + 11]? =
                                  some 0#32 := by
                                rw [hsb_clr]; dsimp only [scr_clr]
                                rw [List.getElem?_set_self (by
                                  rw [List.length_set, hscrl_h, hscp_a]; omega)]
                              exact wl_ext_rehash_loop_wp Γ hEval hnext_le hct.1 hct.2.1 hg_ht_le
                                (hscp_a ▸ hct.2.2.1) hc_cap htlim_le ht2_le hho_n
                                (fun hlt => hsb_clr ▸ congGateInSeq_frame hno_1011 (hnxt_h hlt))
                                hc10_clr hc11_clr hok_clr hm_clr hQ
                                (fun mb ⟨ht_sz_b, _ib, ticks_b, ⟨⟩⟩ hinv => by
                                  rcases hinv with
                                    ⟨hb, vsb, hsz_b, htkb, hnb, h10b, h11b, hokb, hmb⟩
                                  rw [hsz_b]
                                  exact hJs _ mb ⟨hb, vsb, hct.1, hct.2.1, hscp_a ▸ hct.2.2.1, htkb,
                                    hnb, h10b, h11b, hokb, hmb⟩))
        · ftactic =>
            exact ⟨ha, vsa, hht_pos, hht_bnd, hht_cap, ht2_le, hnext_in, hc10_a, hc11_a, hoka, hma⟩
        · ftactic =>
            exact ⟨ha, vsa, hht_pos, hht_bnd, hht_cap, ht2_le, hnext_in, hc10_a, hc11_a, hoka, hma⟩
        · ftactic =>
            exact ⟨ha, vsa, hht_pos, hht_bnd, hht_cap, ht2_le, hnext_in, hc10_a, hc11_a, hoka, hma⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
