/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Worklist Phase Helpers (`Proofs.Congruence.WorklistPhases`)

Sub-expression FrameCalc V2 WP proofs (`wl_pushs_wp`, `wl_push_gate_wp`, `wl_rehash_wp`)
factored out of `kissat_congruence_worklist_wp`.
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
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

public theorem wl_scr_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hc

public theorem wl_repr_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.repr = h0.repr := congrArg FullHdrCfg.repr hc

public theorem wl_scap_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hc

private theorem wl_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

/-! ## 1. Occurrence Push Loop (`wl_pushsExpr` / `wl_pushs_wp`) -/

@[expose] public def wl_pushsExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (reprPtr scrPtr : V i64) (occ_u : V i32) (bkt_64 occ_end0 g : V i64) (arity : V i32)
    (Jocc : L [i64]) : Expr V L rs :=
  .group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.snd.fst, (.var arity, ()))⟩ fun p_72 =>
    .jnz (.var p_72.fst) (
      .let_ ⟨.add i64, (.var g, (.imm 2, ()))⟩ fun p1 =>
      .let_ ⟨.zext 32 64, (.var p.snd.fst, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var p1.fst, (.var p2.fst, ()))⟩ fun p3 =>
      .let_ ⟨.mul i64, (.var p3.fst, (.imm 4, ()))⟩ fun p4 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var p4.fst, ()))⟩ fun p5 =>
      .load i32 (.var p5.fst) fun ld_12 =>
      .call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
        (.var reprPtr, (.var ld_12, ()))
        fun p_78 =>
      .let_ ⟨.lshr i32, (.var p_78.fst, (.imm 1, ()))⟩ fun p_79 =>
      .let_ ⟨.sub i32, (.var occ_u, (.imm 1, ()))⟩ fun p_80 =>
      .let_ ⟨.and i32, (.var p_79.fst, (.var p_80.fst, ()))⟩ fun p_81 =>
      .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun q1 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var q1.fst, ()))⟩ fun q2 =>
      .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun q3 =>
      .store (t := i32) (.var q3.fst) (.var q2.fst) (
      .let_ ⟨.add i64, (.var p.fst, (.imm 1, ()))⟩ fun q4 =>
      .let_ ⟨.mul i64, (.var q4.fst, (.imm 4, ()))⟩ fun q5 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var q5.fst, ()))⟩ fun q6 =>
      .store (t := i32) (.var ld_12) (.var q6.fst) (
      .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun r1 =>
      .let_ ⟨.mul i64, (.var r1.fst, (.imm 4, ()))⟩ fun r2 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var r2.fst, ()))⟩ fun r3 =>
      .let_ ⟨.zext 32 64, (.var p_81.fst, ())⟩ fun r4 =>
      .let_ ⟨.add i64, (.var bkt_64, (.var r4.fst, ()))⟩ fun r5 =>
      .let_ ⟨.mul i64, (.var r5.fst, (.imm 4, ()))⟩ fun r6 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var r6.fst, ()))⟩ fun r7 =>
      .load i32 (.var r7.fst) fun ld_13 => .store (t := i32) (.var ld_13) (.var r3.fst) (
      .let_ ⟨.zext 32 64, (.var p_81.fst, ())⟩ fun s1 =>
      .let_ ⟨.add i64, (.var bkt_64, (.var s1.fst, ()))⟩ fun s2 =>
      .let_ ⟨.mul i64, (.var s2.fst, (.imm 4, ()))⟩ fun s3 =>
      .let_ ⟨.add i64, (.var scrPtr, (.var s3.fst, ()))⟩ fun s4 =>
      .let_ ⟨.trunc 64 32, (.var p.fst, ())⟩ fun s5 =>
      .store (t := i32) (.var s5.fst) (.var s4.fst) (
      .let_ ⟨.add i64, (.var p.fst, (.imm 3, ()))⟩ fun t1 =>
      .let_ ⟨.add i32, (.var p.snd.fst, (.imm 1, ()))⟩ fun t2 =>
      .jump Js.fst (.var t1.fst, (.var t2.fst, ()))))))
    ) (.jump Jocc (.var p.fst, ()))
  ) .nil) fun Js => .jump Js.fst (.var occ_end0, (.imm 0, ()))

public theorem wl_pushs_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    {h0 h_p0 : FullHdr} {vs0 vs_p0 : ArrVals} {hp : BitVec 64} {m_p0 : Mem 64}
    {occ_end g : BitVec 64} {mw1 : BitVec 32}
    {R : Mem 64 → Prop} {Jocc : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc_cap : ctrl_off < h0.scratch_cap.toNat)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ occ_bkt = 2 ^ p)
    (hg_lt : g.toNat < g_len) (hin_g0 : CongGateInSeq vs_p0.scratch_buf g_len g.toNat 0)
    (hst_g1 : vs_p0.scratch_buf[g.toNat + 1]? = some mw1)
    (hocc_fit : occ_end.toNat + (1 + congGateArity mw1) * 3 ≤ ctrl_off)
    (hoe_lo : g_len ≤ occ_end.toNat) (hoe_m3 : (occ_end.toNat - g_len) % 3 = 0)
    (hoe3_n : (occ_end + 3#64).toNat = occ_end.toNat + 3)
    (hok_p0 : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz (occ_end.toNat + 3) h0 h_p0 vs0 vs_p0)
    (hm_p0 : EvHeap h_p0 hp vs_p0 R m_p0)
    (hJocc : ∀ (occ_e' : BitVec 64) me,
      (∃ he vse, g_len ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off ∧
        (occ_e'.toNat - g_len) % 3 = 0 ∧
        (∀ idx < g_len, vse.scratch_buf[idx]? = vs_p0.scratch_buf[idx]?) ∧
        WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 he vs0 vse ∧ EvHeap he hp vse R me) →
      Jocc (occ_e', ()) me) :
    wp Γ Q X (wl_pushsExpr h0.repr h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (occ_end + 3#64) g
      (BitVec.ofNat 32 (congGateArity mw1)) Jocc) m_p0 := by
  have hsc := hok_p0.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscp_p0 := wl_scap_congr hok_p0.1.hdr.cfg
  have hg_co0 := hok_p0.2.2.1.2.2.1
  have hgat0 := congGateSeqOk_at_of_inSeq hok_p0.2.2.2.1 hin_g0
  have ⟨_, mword0, _, hg1_0, _, hbd_g0, hle_st0, _⟩ := hgat0
  have hmw0 : mword0 = mw1 := Option.some.inj (hg1_0.symm.trans hst_g1)
  let arity := BitVec.ofNat 32 (congGateArity mw1)
  have har_n : arity.toNat = congGateArity mw1 :=
    wl_bv32_ofNat_toNat_lt (by
      have := hbd_g0; have := hle_st0; rw [← hscp_p0] at hc_cap; rw [← hmw0]; omega)
  unfold wl_pushsExpr
  refine wp_loop_inv
    (Inv := fun (occ_s, s_i, ()) ms => ∃ hs vss,
      s_i.toNat ≤ arity.toNat ∧ g_len ≤ occ_s.toNat ∧
      occ_s.toNat + 3 * (arity.toNat - s_i.toNat) ≤ ctrl_off ∧
      (occ_s.toNat - g_len) % 3 = 0 ∧
      (∀ idx < g_len, vss.scratch_buf[idx]? = vs_p0.scratch_buf[idx]?) ∧
      CongGateInSeq vss.scratch_buf g_len g.toNat 0 ∧
      vss.scratch_buf[g.toNat + 1]? = some mw1 ∧
      WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off
        ht_off ht_sz occ_s.toNat h0 hs vs0 vss ∧ EvHeap hs hp vss R ms)
    (μ := fun (_, s_i, ()) _ => arity.toNat - s_i.toNat)
    (fun Js _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨h_p0, vs_p0, Nat.zero_le _, by omega, by rw [hoe3_n, har_n]; omega,
            by rw [hoe3_n]; omega, fun _ _ => rfl, hin_g0, hst_g1, hoe3_n ▸ hok_p0, hm_p0⟩)
    (fun Js ⟨occ_s, s_i, ⟨⟩⟩ ms
      ⟨hs, vss, hs_le, hoes_lo, hoes_cap, hoes_m3, hpre0_s, hin_gs, hg1_s, hok_s, hms⟩ ihs => ?_)
  have ⟨hst_s, _, hlay_s, hseq_s, hht_s, hocc_s⟩ := hok_s
  have hscrl_s : vss.scratch_buf.length = hs.scratch_cap.toNat :=
    hst_s.arr_lens .scratch_buf (by decide)
  have hscp_eq := wl_scap_congr hst_s.hdr.cfg
  have hsc_eq := wl_scr_congr hst_s.hdr.cfg
  have hrp_eq := wl_repr_congr hst_s.hdr.cfg
  have hg_co := hlay_s.2.2.1
  have hgat_s := congGateSeqOk_at_of_inSeq hseq_s hin_gs
  have ⟨_, mword, _, hg1, _, hbd_g, _, _, _, _, hrhs, _⟩ := hgat_s
  have hmw : mword = mw1 := Option.some.inj (hg1.symm.trans hg1_s)
  have hm_scr := wl_carve_scr hms
  rw [hsc_eq] at hm_scr
  clear hms
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs_lt : s_i.toNat < arity.toNat := hc
        have hsi_mw : s_i.toNat < congGateArity mword := by rw [hmw, ← har_n]; exact hs_lt
        obtain ⟨rv, hrv_get, hrv_lt⟩ := hrhs s_i.toNat hsi_mw
        have hg2s_n : (g + 2#64 + BitVec.setWidth 64 s_i).toNat = g.toNat + 2 + s_i.toNat := by
          bv_omega
        have hg2s_norm : (g + 2#64 + BitVec.setWidth 64 s_i).toNat = g.toNat + s_i.toNat + 2 := by
          bv_omega
        have hg2s_arr : (g + 2#64 + BitVec.setWidth 64 s_i).toNat < vss.scratch_buf.length := by
          rw [hg2s_n, hscrl_s, hscp_eq]; omega
        have hs_g2s : vss.scratch_buf[(g + 2#64 + BitVec.setWidth 64 s_i).toNat]'hg2s_arr = rv := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hg2s_arr, hg2s_n, hrv_get]
        have hs_g2s0 : vss.scratch_buf[(g + 2 + BitVec.setWidth 64 s_i).toNat]'hg2s_arr = rv :=
          hs_g2s
        have hs_g2s' : vss.scratch_buf[g.toNat + s_i.toNat + 2]'(by
            rw [← hg2s_norm]; exact hg2s_arr) = rv := by
          rw [wl_getElem_congr hg2s_norm.symm _ hg2s_arr, hs_g2s]
        rw [← hsc_eq] at hm_scr
        have hm_pack0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
          (by simpa only [arrAtom] using hm_scr)
        clear hm_scr
        have hm_rp := wl_carve_repr hm_pack0
        rw [hrp_eq] at hm_rp
        clear hm_pack0
        c0_hcall hFind
        refine ⟨F_cur, 2 * hs.cur_vars.toNat, vss.repr, _, hst_s.repr_inv,
          by rw [hs_g2s']; exact hrv_lt, hm_rp, fun rr repr_r mr hrl_r hrepr_r _ _ _ hmr => ?_⟩
        rw [← hrp_eq] at hmr
        have hmr' := wl_pack_set_repr hmr
        have hokr := wlStOk_with_repr hok_s (hrl_r.trans (hst_s.arr_lens .repr (by decide))) hrepr_r
        let vss_r := vss.set .repr repr_r
        have hsb_r : vss_r.scratch_buf = vss.scratch_buf :=
          ArrVals.get_set_ne (a := .repr) (b := .scratch_buf) vss (by decide) repr_r
        let bs := (rr >>> 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
        have hbs_lt : bs.toNat < occ_bkt := by
          dsimp only [bs]; rw [cong_and_sub1_u32_eq_mod hopow]; exact Nat.mod_lt _ ho_pos
        have hlay_r := hlay_s
        rcases hlay_r with ⟨_, _, _, _, _, _, _, _, _, _, _, ho_max, _, _,
          hcq, hqi, hib, hbh, hht_cap, _⟩
        unfold congOccBktMax at ho_max
        have hbs_n : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 bs).toNat =
            bkt_off + bs.toNat := by bv_omega
        have hoes1_n : (occ_s + 1#64).toNat = occ_s.toNat + 1 := by bv_omega
        have hoes2_n : (occ_s + 2#64).toNat = occ_s.toNat + 2 := by bv_omega
        have hoes3_n : (occ_s + 3#64).toNat = occ_s.toNat + 3 := by bv_omega
        have hs1_n : (s_i + 1#32).toNat = s_i.toNat + 1 := by bv_omega
        have hgn_32 : (BitVec.setWidth 32 g).toNat = g.toNat := by bv_omega
        have hocc_32 : (BitVec.setWidth 32 occ_s).toNat = occ_s.toNat := by
          rw [← hscp_p0] at hc_cap; bv_omega
        have hsc_s : hs.scratch_cap.toNat < dimacsBound := by
          rw [hscp_eq, ← hscp_p0]; exact hsc
        have hpres := wl_push3_pres hsc_s hlay_s hscrl_s hseq_s hht_s hocc_s
          (by omega) hbs_lt (hgn_32 ▸ hg_lt) (hgn_32 ▸ hgat_s) (hgn_32 ▸ hin_gs) hrv_lt
        have hm_sc_r := wl_carve_scr hmr'
        rw [hsc_eq, hsb_r] at hm_sc_r
        clear hmr hmr'
        sym =>
          fsteps_nogrp
          · ftactic => rw [show (s_i + 1 : BitVec 32).toNat = s_i.toNat + 1 from hs1_n]; omega
          · ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ m_new pk4 hpk4 _ hm_new
              subst pk1; subst pk2; subst pk3; subst pk4
              have h_arr' : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                  (rr >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat <
                  ((vss.scratch_buf.set occ_s.toNat (BitVec.setWidth 32 g)).set
                    (occ_s + 1).toNat vss.scratch_buf[(g + 2 + s_i.setWidth 64).toNat]).length :=
                by
                  simp only [List.length_set]
                  have heq : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                      (rr >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat =
                      bkt_off + bs.toNat := hbs_n
                  rw [heq, hscrl_s]
                  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbs_lt bkt_off)
                    (Nat.le_trans hbh (Nat.le_trans (Nat.le_add_right _ _) hht_cap))
              let scr2 := (vss.scratch_buf.set occ_s.toNat (BitVec.setWidth 32 g)).set
                (occ_s + 1).toNat vss.scratch_buf[(g + 2 + s_i.setWidth 64).toNat]
              let idx_b := (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                (rr >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat
              have hb_get : scr2[idx_b]'h_arr' =
                  vss.scratch_buf[bkt_off + bs.toNat]?.getD 0xFFFFFFFF#32 := by
                have heq : idx_b = bkt_off + bs.toNat := hbs_n
                dsimp only [scr2]
                rw [List.getElem_set_ne (by rw [heq, show (occ_s + 1 : BitVec 64).toNat =
                    occ_s.toNat + 1 from hoes1_n]; omega),
                  List.getElem_set_ne (by rw [heq]; omega),
                  wl_getElem_congr heq _ (by rw [hscrl_s]; omega),
                  List.getElem?_eq_getElem (by rw [hscrl_s]; omega), Option.getD_some]
              let scr_next := (((vss.scratch_buf.set occ_s.toNat (BitVec.ofNat 32 g.toNat)).set
                (occ_s.toNat + 1) rv).set (occ_s.toNat + 2)
                (vss.scratch_buf[bkt_off + bs.toNat]?.getD 0xFFFFFFFF#32)).set
                (bkt_off + bs.toNat) (BitVec.ofNat 32 occ_s.toNat)
              have hscr_eq_new : ((scr2.set (occ_s + 2).toNat (scr2[idx_b]'h_arr')).set
                  idx_b (BitVec.setWidth 32 occ_s)) = scr_next := by
                rw [hb_get]
                dsimp only [scr2, idx_b]
                rw [hs_g2s0]
                have heq : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                    (rr >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat =
                    bkt_off + bs.toNat := hbs_n
                have hg_32 : BitVec.setWidth 32 g = BitVec.ofNat 32 g.toNat := by bv_omega
                have ho_32 : BitVec.setWidth 32 occ_s = BitVec.ofNat 32 occ_s.toNat := by
                  rw [← hscp_p0] at hc_cap; bv_omega
                rw [heq, show (occ_s + 1 : BitVec 64).toNat = occ_s.toNat + 1 from hoes1_n,
                  show (occ_s + 2 : BitVec 64).toNat = occ_s.toNat + 2 from hoes2_n, hg_32, ho_32]
              have hpre_ps : ∀ idx < g_len, scr_next[idx]? = vss.scratch_buf[idx]? :=
                fun idx hi => by
                  dsimp only [scr_next]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              have hok_ps := wlStOk_with_scr (rs' := hs.res_sz) hokr (hsb_r ▸ hpres.1)
                (hsb_r ▸ hpres.2.1) (hsb_r ▸ hpres.2.2.1) (hsb_r ▸ hpres.2.2.2.1)
                (hsb_r ▸ hpres.2.2.2.2)
              have hhm : EvHeap hs hp (vss_r.set .scratch_buf scr_next) R m_new := by
                have hm_p : EvHeap (hs.set_res_sz hs.res_sz) hp
                    (vss_r.set .scratch_buf scr_next) R m_new :=
                  wl_pack_set_scr (by
                    dsimp only [FullHdr.At]
                    rw [wl_set_res_sz_self hs, hsc_eq, ← hscr_eq_new]
                    framecalc using hm_new)
                simpa [wl_set_res_sz_self hs] using hm_p
              refine ⟨hs, vss_r.set .scratch_buf scr_next,
                by rw [show (s_i + 1 : BitVec 32).toNat = s_i.toNat + 1 from hs1_n]; omega,
                by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n]; omega,
                by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n,
                     show (s_i + 1 : BitVec 32).toNat = s_i.toNat + 1 from hs1_n]; omega,
                by rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n]; omega,
                ?_, ?_, ?_, ?_, hhm⟩
              · intro idx hi
                rw [show (vss_r.set .scratch_buf scr_next).scratch_buf = scr_next from
                  ArrVals.get_set_self vss_r .scratch_buf scr_next]
                exact (hpre_ps idx hi).trans (hpre0_s idx hi)
              · rw [show (vss_r.set .scratch_buf scr_next).scratch_buf = scr_next from
                  ArrVals.get_set_self vss_r .scratch_buf scr_next]
                exact congGateInSeq_frame hpre_ps hin_gs
              · rw [show (vss_r.set .scratch_buf scr_next).scratch_buf = scr_next from
                  ArrVals.get_set_self vss_r .scratch_buf scr_next]
                exact (hpre_ps (g.toNat + 1) (by omega)).trans hg1_s
              · rw [wl_set_res_sz_self hs] at hok_ps
                rw [show (occ_s + 3 : BitVec 64).toNat = occ_s.toNat + 3 from hoes3_n]; exact hok_ps
    · ftactic =>
        rw [← hsc_eq] at hm_scr
        have hm_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
          (by simpa only [arrAtom] using hm_scr)
        exact ⟨hs, vss, hoes_lo, by omega, hoes_m3, hpre0_s, hok_s, hm_pack⟩

/-! ## 2. Push Gate & Occurrence Nodes (`wl_push_gateExpr` / `wl_push_gate_wp`) -/

@[expose] public def wl_push_gateExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (reprPtr scrPtr : V i64) (occ_u : V i32) (bkt_64 occ_end g : V i64) (arity : V i32)
    (Jocc : L [i64]) : Expr V L rs :=
  .let_ ⟨.mul i64, (.var g, (.imm 4, ()))⟩ fun p1 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var p1.fst, ()))⟩ fun p2 =>
  .load i32 (.var p2.fst) fun raw_l =>
  .call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find" (.var reprPtr, (.var raw_l, ()))
    fun rl =>
  .let_ ⟨.lshr i32, (.var rl.fst, (.imm 1, ()))⟩ fun p3 =>
  .let_ ⟨.sub i32, (.var occ_u, (.imm 1, ()))⟩ fun p4 =>
  .let_ ⟨.and i32, (.var p3.fst, (.var p4.fst, ()))⟩ fun b0 =>
  .let_ ⟨.mul i64, (.var occ_end, (.imm 4, ()))⟩ fun q1 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var q1.fst, ()))⟩ fun q2 =>
  .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun q3 =>
  .store (t := i32) (.var q3.fst) (.var q2.fst) (
  .let_ ⟨.add i64, (.var occ_end, (.imm 1, ()))⟩ fun q4 =>
  .let_ ⟨.mul i64, (.var q4.fst, (.imm 4, ()))⟩ fun q5 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var q5.fst, ()))⟩ fun q6 =>
  .store (t := i32) (.var raw_l) (.var q6.fst) (
  .let_ ⟨.add i64, (.var occ_end, (.imm 2, ()))⟩ fun r1 =>
  .let_ ⟨.mul i64, (.var r1.fst, (.imm 4, ()))⟩ fun r2 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var r2.fst, ()))⟩ fun r3 =>
  .let_ ⟨.zext 32 64, (.var b0.fst, ())⟩ fun r4 =>
  .let_ ⟨.add i64, (.var bkt_64, (.var r4.fst, ()))⟩ fun r5 =>
  .let_ ⟨.mul i64, (.var r5.fst, (.imm 4, ()))⟩ fun r6 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var r6.fst, ()))⟩ fun r7 =>
  .load i32 (.var r7.fst) fun ld => .store (t := i32) (.var ld) (.var r3.fst) (
  .let_ ⟨.zext 32 64, (.var b0.fst, ())⟩ fun s1 =>
  .let_ ⟨.add i64, (.var bkt_64, (.var s1.fst, ()))⟩ fun s2 =>
  .let_ ⟨.mul i64, (.var s2.fst, (.imm 4, ()))⟩ fun s3 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var s3.fst, ()))⟩ fun s4 =>
  .let_ ⟨.trunc 64 32, (.var occ_end, ())⟩ fun s5 =>
  .store (t := i32) (.var s5.fst) (.var s4.fst) (
  .let_ ⟨.add i64, (.var occ_end, (.imm 3, ()))⟩ fun t1 =>
  wl_pushsExpr reprPtr scrPtr occ_u bkt_64 t1.fst g arity Jocc))))

public theorem wl_push_gate_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    {h0 hj : FullHdr} {vs0 vsj : ArrVals} {hp : BitVec 64} {mj : Mem 64}
    {occ_end g : BitVec 64} {arity mw1 : BitVec 32}
    {R : Mem 64 → Prop} {Jocc : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc_cap : ctrl_off < h0.scratch_cap.toNat)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ occ_bkt = 2 ^ p)
    (hg_lt : g.toNat < g_len) (hin_g : CongGateInSeq vsj.scratch_buf g_len g.toNat 0)
    (hst_g1 : vsj.scratch_buf[g.toNat + 1]? = some mw1)
    (har_eq : arity.toNat = congGateArity mw1)
    (hfit : occ_end.toNat + (1 + arity.toNat) * 3 ≤ ctrl_off)
    (hoe_lo : g_len ≤ occ_end.toNat) (hoe_m3 : (occ_end.toNat - g_len) % 3 = 0)
    (hokj : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz occ_end.toNat h0 hj vs0 vsj)
    (hmj : EvHeap hj hp vsj R mj)
    (hJocc : ∀ (occ_e' : BitVec 64) me,
      (∃ he vse, g_len ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off ∧
        (occ_e'.toNat - g_len) % 3 = 0 ∧
        (∀ idx < g_len, vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
        WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 he vs0 vse ∧ EvHeap he hp vse R me) →
      Jocc (occ_e', ()) me) :
    wp Γ Q X (wl_push_gateExpr h0.repr h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) occ_end g arity Jocc) mj := by
  have hsc := hokj.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have ⟨hstj, _, hlay_j, hseq_j, hhtj, hocc_j⟩ := hokj
  have hscrl_j : vsj.scratch_buf.length = hj.scratch_cap.toNat :=
    hstj.arr_lens .scratch_buf (by decide)
  have hscp_eq := wl_scap_congr hstj.hdr.cfg
  have hsc_eq := wl_scr_congr hstj.hdr.cfg
  have hrp_eq := wl_repr_congr hstj.hdr.cfg
  have hg_co := hlay_j.2.2.1
  have hgat := congGateSeqOk_at_of_inSeq hseq_j hin_g
  have ⟨lhs0, _, hscr0_g, _, hlhs0_lt, _, _, _, _, _⟩ := hgat
  have hg_arr_j : g.toNat < vsj.scratch_buf.length := by rw [hscrl_j, hscp_eq]; omega
  have hs_g_j : vsj.scratch_buf[g.toNat]'hg_arr_j = lhs0 := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem hg_arr_j, hscr0_g]
  unfold wl_push_gateExpr
  have hm_scr := wl_carve_scr hmj
  rw [hsc_eq] at hm_scr
  clear hmj
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← hsc_eq] at hm_scr
      have hm_pack0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
        (by simpa only [arrAtom] using hm_scr)
      clear hm_scr
      have hm_rp := wl_carve_repr hm_pack0
      rw [hrp_eq] at hm_rp
      clear hm_pack0
      c0_hcall hFind
      refine ⟨F_cur, 2 * hj.cur_vars.toNat, vsj.repr, _, hstj.repr_inv,
        by rw [hs_g_j]; exact hlhs0_lt, hm_rp, fun rl repr_r mi hrl_r hrepr_r _ _ _ hmi => ?_⟩
      rw [← hrp_eq] at hmi
      have hmi' := wl_pack_set_repr hmi
      have hokr := wlStOk_with_repr hokj (hrl_r.trans (hstj.arr_lens .repr (by decide))) hrepr_r
      let vs_r := vsj.set .repr repr_r
      have hsb_r : vs_r.scratch_buf = vsj.scratch_buf :=
        ArrVals.get_set_ne (a := .repr) (b := .scratch_buf) vsj (by decide) repr_r
      let b0 := (rl >>> 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
      have hb0_lt : b0.toNat < occ_bkt := by
        dsimp only [b0]; rw [cong_and_sub1_u32_eq_mod hopow]; exact Nat.mod_lt _ ho_pos
      have hlay_r := hlay_j
      rcases hlay_r with ⟨_, _, _, _, _, _, _, _, _, _, _, ho_max, _, _,
        hcq, hqi, hib, hbh, hht_cap, _⟩
      unfold congOccBktMax at ho_max
      have hoe1_n : (occ_end + 1#64).toNat = occ_end.toNat + 1 := by bv_omega
      have hoe2_n : (occ_end + 2#64).toNat = occ_end.toNat + 2 := by bv_omega
      have hoe3_n : (occ_end + 3#64).toNat = occ_end.toNat + 3 := by bv_omega
      have hb0_n : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 b0).toNat =
          bkt_off + b0.toNat := by bv_omega
      have hgn_32 : (BitVec.setWidth 32 g).toNat = g.toNat := by bv_omega
      have hg_arr_j : g.toNat < vsj.scratch_buf.length := by rw [hscrl_j]; omega
      have hpres := wl_push3_pres hsc hlay_j hscrl_j hseq_j hhtj hocc_j (by omega)
        hb0_lt (hgn_32 ▸ hg_lt) (hgn_32 ▸ hgat) (hgn_32 ▸ hin_g) hlhs0_lt
      have hm_sc_r := wl_carve_scr hmi'
      rw [hsc_eq, hsb_r] at hm_sc_r
      clear hmi hmi'
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ m_new pk4 hpk4 _ hm_new
          subst pk1; subst pk2; subst pk3; subst pk4
          have h_arr' : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
              (rl >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat <
              ((vsj.scratch_buf.set occ_end.toNat (BitVec.setWidth 32 g)).set
                (occ_end + 1).toNat vsj.scratch_buf[g.toNat]).length := by
            simp only [List.length_set]
            have heq : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                (rl >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat =
                bkt_off + b0.toNat := hb0_n
            rw [heq, hscrl_j]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb0_lt bkt_off)
              (Nat.le_trans hbh (Nat.le_trans (Nat.le_add_right _ _) hht_cap))
          let scr2 := (vsj.scratch_buf.set occ_end.toNat (BitVec.setWidth 32 g)).set
            (occ_end + 1).toNat vsj.scratch_buf[g.toNat]
          let idx_b := (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
            (rl >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat
          have hb_get : scr2[idx_b]'h_arr' =
              vsj.scratch_buf[bkt_off + b0.toNat]?.getD 0xFFFFFFFF#32 := by
            have heq : idx_b = bkt_off + b0.toNat := hb0_n
            dsimp only [scr2]
            rw [List.getElem_set_ne (by rw [heq, show (occ_end + 1 : BitVec 64).toNat =
                occ_end.toNat + 1 from hoe1_n]; omega),
              List.getElem_set_ne (by rw [heq]; omega),
              wl_getElem_congr heq _ (by rw [hscrl_j]; omega),
              List.getElem?_eq_getElem (by rw [hscrl_j]; omega), Option.getD_some]
          let scr_p0 := (((vsj.scratch_buf.set occ_end.toNat (BitVec.ofNat 32 g.toNat)).set
            (occ_end.toNat + 1) lhs0).set (occ_end.toNat + 2)
            (vsj.scratch_buf[bkt_off + b0.toNat]?.getD 0xFFFFFFFF#32)).set
            (bkt_off + b0.toNat) (BitVec.ofNat 32 occ_end.toNat)
          have hscr_eq_new : ((scr2.set (occ_end + 2).toNat (scr2[idx_b]'h_arr')).set
              idx_b (BitVec.setWidth 32 occ_end)) = scr_p0 := by
            rw [hb_get]
            dsimp only [scr2, idx_b]
            rw [hs_g_j]
            have heq : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                (rl >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat =
                bkt_off + b0.toNat := hb0_n
            have hg_32 : BitVec.setWidth 32 g = BitVec.ofNat 32 g.toNat := by bv_omega
            have hoe_32 : BitVec.setWidth 32 occ_end = BitVec.ofNat 32 occ_end.toNat := by bv_omega
            rw [heq, show (occ_end + 1 : BitVec 64).toNat = occ_end.toNat + 1 from hoe1_n,
              show (occ_end + 2 : BitVec 64).toNat = occ_end.toNat + 2 from hoe2_n, hg_32, hoe_32]
          have hpre_p0 : ∀ idx < g_len, scr_p0[idx]? = vsj.scratch_buf[idx]? := fun idx hi => by
            dsimp only [scr_p0]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          have hok_p0 := wlStOk_with_scr (rs' := hj.res_sz) hokr (hsb_r ▸ hpres.1)
            (hsb_r ▸ hpres.2.1) (hsb_r ▸ hpres.2.2.1) (hsb_r ▸ hpres.2.2.2.1)
            (hsb_r ▸ hpres.2.2.2.2)
          rw [wl_set_res_sz_self hj] at hok_p0
          have hm_p0 : EvHeap hj hp (vs_r.set .scratch_buf scr_p0) R m_new := by
            have hm_p : EvHeap (hj.set_res_sz hj.res_sz) hp
                (vs_r.set .scratch_buf scr_p0) R m_new :=
              wl_pack_set_scr (by
                dsimp only [FullHdr.At]
                rw [wl_set_res_sz_self hj, hsc_eq, ← hscr_eq_new]
                framecalc using hm_new)
            simpa [wl_set_res_sz_self hj] using hm_p
          have har_32 : arity = BitVec.ofNat 32 (congGateArity mw1) := by bv_omega
          have hsb_p0 : (vs_r.set .scratch_buf scr_p0).scratch_buf = scr_p0 :=
            ArrVals.get_set_self vs_r .scratch_buf scr_p0
          rw [har_32]
          exact wl_pushs_wp Γ hFind hc_cap ho_pos hopow hg_lt
            (hsb_p0 ▸ congGateInSeq_frame hpre_p0 hin_g)
            (hsb_p0 ▸ (hpre_p0 (g.toNat + 1) (by omega)).trans hst_g1)
            (by rw [← har_eq]; exact hfit) hoe_lo hoe_m3 hoe3_n hok_p0 hm_p0
            fun occ_e' me ⟨he, vse, h1, h2, h3, hpre_se, h4, h5⟩ =>
              hJocc occ_e' me ⟨he, vse, h1, h2, h3,
                fun idx hi => (hpre_se idx hi).trans (hsb_p0 ▸ hpre_p0 idx hi), h4, h5⟩

/-! ## 3. Rehash Phase (`wl_rehashLoopExpr` / `wl_rehashExpr` / `wl_rehash_wp`) -/

@[expose] public def wl_rehashLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff ht_sz_c gLen ctrlOff reh_c ticks_n ih : V i64) (ep : V i32)
    (Jreh : L [i64, i64, i64, i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun Js_9 => .cons (fun p_87 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_87.snd.fst, (.var gLen, ()))⟩ fun p_88 =>
    .jnz (.var p_88.fst) (
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p_89 =>
      .load i64 (.var p_89.fst) fun ld_14 =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld_14, (.imm 0, ()))⟩ fun p_90 =>
      .jnz (.var p_90.fst) (
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_87.fst, (.var tlim, ()))⟩ fun p_91 =>
        .jnz (.var p_91.fst) (
          .let_ ⟨.add i64, (.var p_87.snd.fst, (.imm 1, ()))⟩ fun p1 =>
          .let_ ⟨.mul i64, (.var p1.fst, (.imm 4, ()))⟩ fun p2 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p2.fst, ()))⟩ fun p3 =>
          .load i32 (.var p3.fst) fun ld =>
          .group (sig := [[i32]]) (fun _Js => .cons (fun p_95 =>
            .group (sig := [[i32]]) (fun _Js2 => .cons (fun p_str =>
              .let_ ⟨.add i64, (.var p_87.fst, (.imm 1, ()))⟩ fun p_96 =>
              .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                "kissat_congruence_eval_gate"
                (.var hp, (.var p_87.snd.fst, (.var htOff, (.var ht_sz_c,
                  (.var ep, (.var ctrlOff, ())))))) fun p =>
              .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
              .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
              .jnz (.var p.fst) (.ret (.imm 20, ())) (
                .let_ ⟨.add i64, (.var p_87.snd.fst, (.imm 2, ()))⟩ fun p =>
                .let_ ⟨.zext 32 64, (.var p_str.fst, ())⟩ fun p_97 =>
                .let_ ⟨.add i64, (.var p.fst, (.var p_97.fst, ()))⟩ fun p =>
                .jump Js_9.fst (.var p_96.fst, (.var p.fst, ())))
            ) .nil) fun Js2 =>
            .let_ ⟨.and i32, (.var ld, (.imm 0x08000000, ()))⟩ fun p =>
            .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
            .jnz (.var p.fst) (.jump Js2.fst (.imm 3, ())) (.jump Js2.fst (.var p_95.fst, ()))
          ) .nil) fun Js =>
          .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun p =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
          .jnz (.var p.fst)
            (.let_ ⟨.and i32, (.var ld, (.imm 268435455, ()))⟩ fun p =>
              .jump Js.fst (.var p.fst, ()))
            (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
              .jump Js.fst (.var p.fst, ()))
        ) (.jump Jreh (.var ht_sz_c, (.var ih, (.var p_87.fst,
            (.var reh_c, (.var p_87.snd.fst, ()))))))
      ) (.jump Jreh (.var ht_sz_c, (.var ih, (.var p_87.fst,
          (.var reh_c, (.var p_87.snd.fst, ()))))))
    ) (.jump Jreh (.var ht_sz_c, (.var ih, (.var p_87.fst,
        (.var reh_c, (.var p_87.snd.fst, ()))))))
  ) .nil) fun Js => .jump Js.fst (.var ticks_n, (.imm 0, ()))

@[expose] public def wl_rehashExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff htSz gLen ctrlOff rehashes ticks_n : V i64) (ep : V i32) (dg : V .bool)
    (Jreh : L [i64, i64, i64, i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun _Js_7 => .cons (fun p_83 =>
    .group (sig := [[i64]]) (fun Js_8 => .cons (fun p_84 =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_84.fst, (.var p_83.fst, ()))⟩ fun p_85 =>
      .jnz (.var p_85.fst) (
        .let_ ⟨.add i64, (.var htOff, (.var p_84.fst, ()))⟩ fun p1 =>
        .let_ ⟨.mul i64, (.var p1.fst, (.imm 4, ()))⟩ fun p2 =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p2.fst, ()))⟩ fun p3 =>
        .store (t := i32) (.imm 4294967295) (.var p3.fst) (
        .let_ ⟨.add i64, (.var p_84.fst, (.imm 1, ()))⟩ fun p4 =>
        .jump Js_8.fst (.var p4.fst, ()))
      ) (
        .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p_86 =>
        .store (t := i64) (.imm 0) (.var p_86.fst) (
        wl_rehashLoopExpr hp scrPtr tlim htOff p_83.fst gLen ctrlOff p_83.snd.fst
          ticks_n p_84.fst ep Jreh)
      )
    ) .nil) fun Js => .jump Js.fst (.imm 0, ())
  ) .nil) fun Js => .jnz (.var dg) (
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_83 =>
    .let_ ⟨.shl i64, (.var htSz, (.var p_83.fst, ()))⟩ fun p_84 =>
    .let_ ⟨.add i64, (.var ctrlOff, (.imm 7, ()))⟩ fun p =>
    .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
    .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
    .let_ ⟨.trunc 64 32, (.var p_84.fst, ())⟩ fun p_85 =>
    .store (t := i32) (.var p_85.fst) (.var p.fst)
      (.jump Js.fst (.var p_84.fst, (.var rehashes, ())))
  ) (.let_ ⟨.add i64, (.var rehashes, (.imm 1, ()))⟩ fun p =>
     .jump Js.fst (.var htSz, (.var p.fst, ())))

private theorem wl_rehash_loop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off inq_off q_off ht_off occ_end : Nat}
    {h0 h_clr : FullHdr} {vs0 vs_clr : ArrVals}
    {hp g_len ctrl_off tlim ht_sz_c reh_c ih ticks_o ticks_n : BitVec 64}
    {ql ep : BitVec 32} {m_clr : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jreh : Cont [i64, i64, i64, i64, i64]}
    (hht_pos_c : 0 < ht_sz_c.toNat) (hht_bnd_c : ht_sz_c.toNat < 2 ^ 30)
    (hht_max_c : ht_sz_c.toNat ≤ 2 * congHashMaxSz) (hg_ht_le : g_len.toNat ≤ ht_off)
    (hht_cap_c : ht_off + ht_sz_c.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (htn_lt : ticks_n.toNat < tlim.toNat) (hta_lo : ticks_o.toNat ≤ ticks_n.toNat)
    (hta_clr : ticks_o.toNat = ticks_n.toNat → h_clr.inconsistent = 0#64 ∧
      (vs_clr.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)
    (hreh_c : reh_c.toNat ≤ 4) (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hok_clr : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
      ht_off ht_sz_c.toNat occ_end h0 h_clr vs0 vs_clr)
    (hm_clr : EvHeap h_clr hp vs_clr R m_clr)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJreh : ∀ ys mb,
      (match ys with
        | (ht_sz_b, _i_b, ticks_b, reh_b, _g_b, ()) => ∃ hb vsb,
          0 < ht_sz_b.toNat ∧ ht_sz_b.toNat ≤ 2 * congHashMaxSz ∧ ht_sz_b.toNat < 2 ^ 30 ∧
          ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ reh_b.toNat ≤ 4 ∧
          ticks_o.toNat ≤ ticks_b.toNat ∧ ticks_b.toNat ≤ tlim.toNat ∧
          (ticks_o.toNat < ticks_b.toNat ∨ (hb.inconsistent = 0#64 ∧
            (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)) ∧
          WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
            q_off ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb) →
      Jreh ys mb) :
    wp Γ Q X (wl_rehashLoopExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      ht_sz_c g_len ctrl_off reh_c ticks_n ih ep Jreh) m_clr := by
  have hsc := hok_clr.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  unfold wl_rehashLoopExpr
  refine wp_loop_inv
    (Inv := fun (tk, gh, ()) mg => ∃ hg vsg,
      ticks_o.toNat ≤ tk.toNat ∧ tk.toNat ≤ tlim.toNat ∧
      (ticks_o.toNat < tk.toNat ∨ (hg.inconsistent = 0#64 ∧
        (vsg.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)) ∧
      gh.toNat ≤ g_len.toNat ∧
      (gh.toNat < g_len.toNat → CongGateInSeq vsg.scratch_buf g_len.toNat gh.toNat 0) ∧
      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
        ht_off ht_sz_c.toNat occ_end h0 hg vs0 vsg ∧ EvHeap hg hp vsg R mg)
    (μ := fun (_, gh, ()) _ => g_len.toNat - gh.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨h_clr, vs_clr, hta_lo, by omega, ?_, Nat.zero_le _,
            (fun h => .here h), hok_clr, hm_clr⟩
          rcases Nat.lt_or_eq_of_le hta_lo with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr (hta_clr heq))
    (fun _ ⟨tk, gh, ⟨⟩⟩ mg ⟨hg, vsg, htk_lo, htk_le, hstep_g, hgh_le, hin_gh, hok_g, hmg⟩ ihg => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htk_lt : tk.toNat < tlim.toNat := hc
        have hg_lt : gh.toNat < g_len.toNat := by assumption
        have hst_g := hok_g.1
        have hscrl_g : vsg.scratch_buf.length = hg.scratch_cap.toNat :=
          hst_g.arr_lens .scratch_buf (by decide)
        have hscp_g := wl_scap_congr hst_g.hdr.cfg
        have hsc_g := wl_scr_congr hst_g.hdr.cfg
        have hin_g := hin_gh hg_lt
        have hgat_g := congGateSeqOk_at_of_inSeq hok_g.2.2.2.1 hin_g
        have ⟨_, mw, _, hscr_g1, _, hbd_g, hle_st, _, _, _, _, _⟩ := hgat_g
        have hg1_n : (gh + 1#64).toNat = gh.toNat + 1 := by bv_omega
        have hg1_arr : (gh + 1#64).toNat < vsg.scratch_buf.length := by
          rw [hg1_n, hscrl_g, hscp_g]; omega
        have hsg_g1 : vsg.scratch_buf[(gh + 1#64).toNat]'hg1_arr = mw := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hg1_arr, hg1_n, hscr_g1]
        have hg1_arr' : gh.toNat + 1 < vsg.scratch_buf.length := by rw [← hg1_n]; exact hg1_arr
        have hsg_g1' : vsg.scratch_buf[gh.toNat + 1]'hg1_arr' = mw := by
          rw [wl_getElem_congr hg1_n.symm hg1_arr' hg1_arr, hsg_g1]
        have hm_scr := wl_carve_scr hmg
        rw [hsc_g] at hm_scr
        clear hmg
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun (arity, ()) ma_g => ma_g = mg ∧
                arity.toNat = congGateArity mw ∧ arity.toNat ≤ g_len.toNat)
              (fun _ ⟨arity, ⟨⟩⟩ ma_g ⟨hma_g, har_eq, har_le⟩ => by
                subst hma_g
                refine wp_join_group
                  (fun (stride, ()) ms_g => ms_g = ma_g ∧
                    stride.toNat = congGateStride mw ∧ stride.toNat ≤ g_len.toNat)
                  (fun _ ⟨stride, ⟨⟩⟩ ms_g ⟨hms_g, hstr_eq, hstr_le⟩ => by
                    subst hms_g
                    have htk1 : (tk + 1#64).toNat = tk.toNat + 1 := by bv_omega
                    have hng : (gh + 2#64 + BitVec.setWidth 64 stride).toNat =
                        gh.toNat + 2 + stride.toNat := by bv_omega
                    have hmin_st := (congGateAt_min_step hgat_g).1
                    have hm_mw : vsg.scratch_buf[gh.toNat + 1]?.getD 0#32 = mw := by
                      rw [hscr_g1, Option.getD_some]
                    rw [hm_mw] at hmin_st
                    have hgh'_le : (gh + 2#64 + BitVec.setWidth 64 stride).toNat ≤ g_len.toNat := by
                      rw [hng, hstr_eq]; exact hbd_g
                    rw [← hsc_g] at hm_scr
                    have hmg_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
                      (by simpa only [arrAtom] using hm_scr)
                    clear hm_scr
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        c0_hcall hEval
                        refine ⟨congAndArityMax, F0, F_cur, hg, vsg, vsg.scratch_buf,
                          g_len.toNat, R, Nat.le_refl _, hst_g.arr_lens, hst_g.core, hok_g.2.1,
                          hst_g.repr_inv, hht_pos_c, hht_bnd_c, hg_lt,
                          by rw [hho_n]; exact hg_ht_le,
                          by rw [hho_n, hscp_g]; exact hht_cap_c,
                          fun _ _ => rfl, hgat_g, hok_g.2.2.2.1, hin_g,
                          by rw [hho_n]; exact hok_g.2.2.2.2.1,
                          Or.inr ⟨occ_bkt, bkt_off, inq_off, q_off,
                            by rw [hho_n]; exact hok_g.2.2.1⟩, hmg_pack, ?_⟩
                        intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj hexj
                          hdlj hdj hrefsj hreprj hprefj hseqj hstrj _ hhtj hqj hfrj he2u hmj
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hstj : CongCoreState F0 F_cur congEvalGateArrs h0 hj vs0 vsj :=
                                ⟨hlenj, hcorej, hst_g.hdr.trans ⟨hcfgj, hcvj, hflj, harj, htpj,
                                  hmcj, hexj, hdlj, hdj⟩, hrefsj.trans hst_g.arena_refs, hreprj⟩
                              exact hQ 20#64 hj vsj mj hstj.hdr.cfg hstj.arr_lens hstj.core hclrj
                                hstj.hdr.cur_vars hstj.hdr.fuel hstj.hdr.arena_len hstj.hdr.tmp_len
                                hstj.hdr.min_clr_len hstj.hdr.extend_len hstj.hdr.delayed_len
                                hstj.hdr.d_eq hstj.arena_refs hstj.repr_inv (Or.inr rfl)
                                (fun _ => he2u hc) hmj
                          · ftactic =>
                              rw [show (gh + 2 + BitVec.setWidth 64 stride).toNat =
                                gh.toNat + 2 + stride.toNat from hng, hstr_eq]
                              exact Nat.sub_lt_sub_left hg_lt (by omega)
                          · ftactic =>
                              have hokj := wlStOk_of_eval hok_g
                                (by rw [hscp_g]; exact hc_cap) hin_g hcfgj hlenj
                                hcorej hclrj hcvj hflj harj htpj hmcj hexj hdlj hdj hrefsj hreprj
                                hprefj hseqj hstrj (by rw [hho_n] at hhtj; exact hhtj)
                                (by rw [hho_n] at hqj; exact hqj)
                                fun idx h1 h2 hdis =>
                                  ⟨(hfrj (by simpa using hc) idx h1
                                     (by rw [hho_n]; exact h2) hdis).1,
                                   fun o b i q hl => (hfrj (by simpa using hc) idx h1
                                     (by rw [hho_n]; exact h2) hdis).2
                                     o b i q (by rw [hho_n]; exact hl)⟩
                              have hin_gj := congGateInSeq_replace_gate hok_g.2.2.2.1 hin_g
                                hprefj hstrj hin_g
                              have htk1' : (tk + 1 : BitVec 64).toNat = tk.toNat + 1 := htk1
                              refine ⟨hj, vsj, by rw [htk1']; omega, by rw [htk1']; omega,
                                Or.inl (by rw [htk1']; omega), hgh'_le, fun hlt' => ?_,
                                hokj, hmj⟩
                              exact congGateInSeq_step_prefix (by omega) hlt'
                                (by rw [show (gh + 2 + BitVec.setWidth 64 stride).toNat =
                                  gh.toNat + 2 + stride.toNat from hng,
                                  hstr_eq, ← hm_mw, ← hstrj]) hin_gj)
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hfl : (mw &&& 0x08000000#32) ≠ 0#32 := by
                            simpa [hsg_g1'] using hc
                          refine ⟨rfl, (congGateStride_of_flag hfl).symm, ?_⟩
                          change 3 ≤ g_len.toNat
                          rw [congGateStride_of_flag hfl] at hbd_g; omega
                      · ftactic =>
                          have hnf : (mw &&& 0x08000000#32) = 0#32 := by
                            simpa [hsg_g1'] using hc
                          exact ⟨rfl, by rw [congGateStride_eq_arity hnf]; exact har_eq, har_le⟩))
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have ht3 : (mw >>> 28) = 3#32 := by simpa [hsg_g1'] using hc
                      rw [hsg_g1']
                      refine ⟨rfl, (congGateArity_of_eq3 ht3).symm, ?_⟩
                      have har_m := (congGateArity_of_eq3 ht3).symm
                      change (mw &&& 0x0FFFFFFF#32).toNat ≤ g_len.toNat
                      rw [har_m]; omega
                  · ftactic =>
                      have hne3 : (mw >>> 28) ≠ 3#32 := fun h =>
                        hc (by simpa [hsg_g1'] using h)
                      rw [hsg_g1']
                      refine ⟨rfl, (congGateArity_of_ne3 hne3).symm, ?_⟩
                      have har_m := (congGateArity_of_ne3 hne3).symm
                      change (mw &&& 0xFF#32).toNat ≤ g_len.toNat
                      rw [har_m]; omega)
    · ftactic =>
        exact ⟨hg, vsg, hht_pos_c, hht_max_c, hht_bnd_c, hht_cap_c, hreh_c, htk_lo, htk_le,
          hstep_g, hok_g, hmg⟩
    · ftactic =>
        exact ⟨hg, vsg, hht_pos_c, hht_max_c, hht_bnd_c, hht_cap_c, hreh_c, htk_lo, htk_le,
          hstep_g, hok_g, hmg⟩
    · ftactic =>
        exact ⟨hg, vsg, hht_pos_c, hht_max_c, hht_bnd_c, hht_cap_c, hreh_c, htk_lo, htk_le,
          hstep_g, hok_g, hmg⟩

public theorem wl_rehash_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ht_sz_o g_len ctrl_off tlim ticks_o rehashes_o ticks_n : BitVec 64} {ql ep : BitVec 32}
    {dg : Bool} {ma : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jreh : Cont [i64, i64, i64, i64, i64]}
    (hg_pos : 0 < g_len.toNat) (hht_pos : 0 < ht_sz_o.toNat)
    (hht_bnd : ht_sz_o.toNat < 2 ^ 30) (hht_max : ht_sz_o.toNat ≤ 2 * congHashMaxSz)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap : ht_off + ht_sz_o.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (htn_lt : ticks_n.toNat < tlim.toNat) (hta_lo : ticks_o.toNat ≤ ticks_n.toNat)
    (hta_eq : ticks_o.toNat = ticks_n.toNat → ha.inconsistent = 0#64 ∧
      (vsa.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)
    (hdg : dg = true →
      ht_sz_o.toNat < 8388608 ∧ ht_off + (ht_sz_o <<< 1#64).toNat ≤ h0.scratch_cap.toNat)
    (hdf : dg = false → rehashes_o.toNat < 4) (hreh_le : rehashes_o.toNat ≤ 4)
    (hoka : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
      q_off ht_off ht_sz_o.toNat occ_end h0 ha vs0 vsa)
    (hma : EvHeap ha hp vsa R ma)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJreh : ∀ ys mb,
      (match ys with
        | (ht_sz_b, _i_b, ticks_b, reh_b, _g_b, ()) => ∃ hb vsb,
          0 < ht_sz_b.toNat ∧ ht_sz_b.toNat ≤ 2 * congHashMaxSz ∧ ht_sz_b.toNat < 2 ^ 30 ∧
          ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ reh_b.toNat ≤ 4 ∧
          ticks_o.toNat ≤ ticks_b.toNat ∧ ticks_b.toNat ≤ tlim.toNat ∧
          (ticks_o.toNat < ticks_b.toNat ∨ (hb.inconsistent = 0#64 ∧
            (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)) ∧
          WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
            q_off ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb) →
      Jreh ys mb) :
    wp Γ Q X (wl_rehashExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      ht_sz_o g_len ctrl_off rehashes_o ticks_n ep dg Jreh) ma := by
  have hsc := hoka.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscrl_a : vsa.scratch_buf.length = ha.scratch_cap.toNat :=
    hoka.1.arr_lens .scratch_buf (by decide)
  have hscp_a := wl_scap_congr hoka.1.hdr.cfg
  have hsc_a := wl_scr_congr hoka.1.hdr.cfg
  have hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off := by bv_omega
  unfold wl_rehashExpr
  refine wp_join_group
    (fun (ht_sz_c, reh_c, ()) m_c => ∃ hc_h vsc,
      0 < ht_sz_c.toNat ∧ ht_sz_c.toNat ≤ 2 * congHashMaxSz ∧ ht_sz_c.toNat < 2 ^ 30 ∧
      ht_off + ht_sz_c.toNat ≤ h0.scratch_cap.toNat ∧ reh_c.toNat ≤ 4 ∧
      CongCoreState F0 F_cur congEvalGateArrs h0 hc_h vs0 vsc ∧
      CongLitMarksClear hc_h.max_vars.toNat vsc.lit_mark ∧
      CongCtrlLayout hc_h vsc.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off
        inq_off q_off ht_off ht_sz_c.toNat ∧
      CongGateSeqOk congAndArityMax F_cur hc_h.cur_vars.toNat vsc.scratch_buf g_len.toNat 0 ∧
      CongOccNodesOk F_cur hc_h.cur_vars.toNat g_len.toNat occ_end ctrl_off.toNat bkt_off
        occ_bkt vsc.scratch_buf ∧
      (ticks_o.toNat = ticks_n.toNat → hc_h.inconsistent = 0#64 ∧
        (vsc.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat) ∧
      EvHeap hc_h hp vsc R m_c)
    (fun Js_7 ⟨ht_sz_c, reh_c, ⟨⟩⟩ m_c
      ⟨hc_h, vsc, hht_pos_c, hht_max_c, hht_bnd_c, hht_cap_c, hreh_c, hst_c, hclr_c,
        hlay_c, hseq_c, hocc_c, hta_c, hm_c⟩ => ?_)
    (fun Js_7 _ => ?_)
  · have hsc_c := wl_scr_congr hst_c.hdr.cfg
    have hscp_c := wl_scap_congr hst_c.hdr.cfg
    refine wp_loop_inv
      (Inv := fun (ih, ()) mh => ∃ vsh,
        ih.toNat ≤ ht_sz_c.toNat ∧
        (∀ a, a ≠ .scratch_buf → vsh a = vsc a) ∧
        vsh.scratch_buf.length = hc_h.scratch_cap.toNat ∧
        CongCtrlLayout hc_h vsh.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off
          inq_off q_off ht_off ht_sz_c.toNat ∧
        CongGateSeqOk congAndArityMax F_cur hc_h.cur_vars.toNat vsh.scratch_buf g_len.toNat 0 ∧
        (∀ k < ih.toNat, vsh.scratch_buf[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
        CongOccNodesOk F_cur hc_h.cur_vars.toNat g_len.toNat occ_end ctrl_off.toNat bkt_off
          occ_bkt vsh.scratch_buf ∧
        (ticks_o.toNat = ticks_n.toNat →
          (vsh.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat) ∧
        EvHeap hc_h hp vsh R mh)
      (μ := fun (ih, ()) _ => ht_sz_c.toNat - ih.toNat)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨vsc, Nat.zero_le _, fun _ _ => rfl, hst_c.arr_lens .scratch_buf (by decide),
              hlay_c, hseq_c, fun _ h => absurd h (Nat.not_lt_zero _), hocc_c,
              fun h => (hta_c h).2, hm_c⟩)
      (fun _ ⟨ih, ⟨⟩⟩ mh ⟨vsh, hih_le, hvsh_eq, hscrl_h, hlay_h, hseq_h, hht_h, hocc_h, hql_h,
        hm_h⟩ ihs => ?_)
    have hm_scr := wl_carve_scr hm_h
    rw [hsc_c] at hm_scr
    clear hm_h
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hih_lt : ih.toNat < ht_sz_c.toNat := hc
          have hstep := wl_rehash_clear_step (by rw [hscp_c, ← hscp_a]; exact hsc)
            hlay_h hscrl_h hseq_h hht_h hocc_h hih_lt
          exact Nat.sub_lt_sub_left hih_lt
            (by rw [show (ih + 1 : BitVec 64).toNat = ih.toNat + 1 from hstep.2.2.1]; omega)
      · ftactic =>
          have hih_lt : ih.toNat < ht_sz_c.toNat := hc
          have hstep := wl_rehash_clear_step (by rw [hscp_c, ← hscp_a]; exact hsc)
            hlay_h hscrl_h hseq_h hht_h hocc_h hih_lt
          rename_i m_new pk' hpk_eq _ hm_new
          let scrh' := vsh.scratch_buf.set (ht_off + ih.toNat) 0xFFFFFFFF#32
          let vsh' := vsh.set .scratch_buf scrh'
          have hhm : EvHeap hc_h hp vsh' R m_new := by
            have hm_p : EvHeap (hc_h.set_res_sz hc_h.res_sz) hp vsh' R m_new :=
              wl_pack_set_scr (by
                dsimp only [FullHdr.At]
                rw [wl_set_res_sz_self hc_h, hsc_c]
                rw [hpk_eq, show ih.toNat + ht_off = ht_off + ih.toNat from Nat.add_comm _ _,
                  show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl] at hm_new
                framecalc using hm_new)
            simpa [wl_set_res_sz_self hc_h] using hm_p
          refine ⟨vsh',
            by rw [show (ih + 1 : BitVec 64).toNat = ih.toNat + 1 from hstep.2.2.1]; omega,
            fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hhm⟩
          · rw [show vsh' a = vsh a from ArrVals.get_set_ne vsh ha scrh']; exact hvsh_eq a ha
          · rw [show vsh'.scratch_buf = scrh' from ArrVals.get_set_self vsh .scratch_buf scrh']
            exact hstep.2.2.2.1
          · rw [show vsh'.scratch_buf = scrh' from ArrVals.get_set_self vsh .scratch_buf scrh']
            exact hstep.2.2.2.2.1
          · rw [show vsh'.scratch_buf = scrh' from ArrVals.get_set_self vsh .scratch_buf scrh']
            exact hstep.2.2.2.2.2.1
          · rw [show vsh'.scratch_buf = scrh' from ArrVals.get_set_self vsh .scratch_buf scrh',
              show (ih + 1 : BitVec 64).toNat = ih.toNat + 1 from hstep.2.2.1]
            exact hstep.2.2.2.2.2.2.1
          · rw [show vsh'.scratch_buf = scrh' from ArrVals.get_set_self vsh .scratch_buf scrh']
            exact hstep.2.2.2.2.2.2.2
          · intro heq
            rw [show vsh'.scratch_buf = scrh' from ArrVals.get_set_self vsh .scratch_buf scrh']
            rw [List.getElem?_set_ne (by
              rcases hlay_h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, _⟩
              omega)]
            exact hql_h heq
      · ftactic =>
          have hih_not : ¬ ih.toNat < ht_sz_c.toNat := hc
          have hih_eq : ih.toNat = ht_sz_c.toNat := by omega
          rw [← hsc_c] at hm_scr
          have hm_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
            (by simpa only [arrAtom] using hm_scr)
          clear hm_scr
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_new hm_new
              obtain ⟨h_clr, h_clr_eq⟩ : ∃ h_clr : FullHdr, h_clr = hc_h.set_res_sz 0#64 :=
                ⟨_, rfl⟩
              have hv_self : vsh.set .scratch_buf vsh.scratch_buf = vsh := by
                apply ArrVals.ext; intro a; cases a <;> rfl
              have hm_clr : EvHeap h_clr hp vsh R m_new := by
                have hm_p : EvHeap (hc_h.set_res_sz 0#64) hp
                    (vsh.set .scratch_buf vsh.scratch_buf) R m_new :=
                  wl_pack_set_scr (by
                    dsimp only [FullHdr.At]
                    rw [hsc_c]
                    framecalc using hm_new)
                rw [hv_self, ← h_clr_eq] at hm_p
                exact hm_p
              have hcfg_clr : hc_h.CfgEq h_clr := by rw [h_clr_eq]; rfl
              have hcv_clr : h_clr.cur_vars = hc_h.cur_vars := by rw [h_clr_eq]; rfl
              have hsc_cl : h_clr.scratch_cap = hc_h.scratch_cap := by rw [h_clr_eq]; rfl
              have hlen_h : ArrLensOk h_clr congEvalGateArrs vsh := fun a ha => by
                rw [← expectedArrLen_congr_hdr hcfg_clr.symm a]
                by_cases hsa : a = .scratch_buf
                · subst hsa; exact hscrl_h
                · rw [hvsh_eq a hsa]; exact hst_c.arr_lens a ha
              have hcore_h := cg_congDenseCore_congr (h' := h_clr) hst_c.core hcfg_clr
                hcv_clr (by rw [h_clr_eq]; rfl) (by rw [h_clr_eq]; rfl) (by rw [h_clr_eq]; rfl)
                (by rw [h_clr_eq]; exact hst_c.core.cur_level_zero)
                (by rw [h_clr_eq]; rfl) (by rw [h_clr_eq]; rfl)
                (by rw [h_clr_eq]; exact hst_c.core.witness.inconsistent_sound)
                (hvsh_eq .values (by decide)) (hvsh_eq .level (by decide))
                (hvsh_eq .reason (by decide)) (hvsh_eq .trail (by decide))
                (hvsh_eq .trail_pos (by decide)) (hvsh_eq .frame_trail (by decide))
                (hvsh_eq .arena (by decide)) (hvsh_eq .watch_vec (by decide))
                (hvsh_eq .watch_stk (by decide))
              have hclr_h : CongLitMarksClear h_clr.max_vars.toNat vsh.lit_mark := by
                rw [h_clr_eq, show (hc_h.set_res_sz 0#64).max_vars = hc_h.max_vars from rfl,
                  show vsh.lit_mark = vsc.lit_mark from hvsh_eq .lit_mark (by decide)]
                exact hclr_c
              have hrefs_h : arenaClauseRefs vsh.arena h_clr.arena_len.toNat =
                  arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                rw [h_clr_eq, show (hc_h.set_res_sz 0#64).arena_len = hc_h.arena_len from rfl,
                  show vsh.arena = vsc.arena from hvsh_eq .arena (by decide)]
                exact hst_c.arena_refs
              have hrepr_h : CongReprInv F_cur (2 * h_clr.cur_vars.toNat) vsh.repr := by
                rw [hcv_clr, show vsh.repr = vsc.repr from hvsh_eq .repr (by decide)]
                exact hst_c.repr_inv
              have hht_clr : CongHtInv congAndArityMax F_cur h_clr.cur_vars.toNat
                  vsh.scratch_buf vsh.scratch_buf g_len.toNat ht_off ht_sz_c.toNat := by
                rw [hcv_clr]
                exact fun k hk => Or.inl (by rw [← hih_eq] at hk; exact hht_h k hk)
              have hst_clr : CongCoreState F0 F_cur congEvalGateArrs h0 h_clr vs0 vsh :=
                ⟨hlen_h, hcore_h, hst_c.hdr.trans ⟨hcfg_clr, hcv_clr,
                  by rw [h_clr_eq]; rfl, by rw [h_clr_eq]; rfl, by rw [h_clr_eq]; rfl,
                  by rw [h_clr_eq]; rfl, by rw [h_clr_eq]; rfl, by rw [h_clr_eq]; rfl,
                  by rw [h_clr_eq]; rfl⟩,
                  hrefs_h, hrepr_h⟩
              have hlay_clr : CongCtrlLayout h_clr vsh.scratch_buf g_len.toNat ctrl_off.toNat
                  occ_bkt bkt_off inq_off q_off ht_off ht_sz_c.toNat := by
                rcases hlay_h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
                  a15, a16, a17, a18, a19, rest⟩
                exact ⟨by rw [hsc_cl]; exact a1, by rw [hsc_cl]; exact a2,
                  a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                  by rw [hsc_cl]; exact a19, rest⟩
              have hok_clr : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
                  q_off ht_off ht_sz_c.toNat occ_end h0 h_clr vs0 vsh :=
                ⟨hst_clr, hclr_h, hlay_clr, hcv_clr ▸ hseq_h, hht_clr, hcv_clr ▸ hocc_h⟩
              exact wl_rehash_loop_wp Γ hEval hht_pos_c hht_bnd_c hht_max_c hg_ht_le hht_cap_c
                hc_cap htlim_le htn_lt hta_lo
                (fun heq => ⟨by rw [h_clr_eq]; exact (hta_c heq).1, hql_h heq⟩)
                hreh_c hho_n hok_clr hm_clr hQ hJreh
  · by_cases hdg_t : dg = true
    · have hct := wl_do_grow_ctrl hoka.2.2.1 hscrl_a (hscp_a ▸ hdg hdg_t)
      have hc7_n : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 := by
        have := hoka.2.2.1.2.1; bv_omega
      have hc7_arr : (ctrl_off + 7#64).toNat < vsa.scratch_buf.length := by
        rw [hc7_n, hscrl_a]; have := hoka.2.2.1.2.1; omega
      have hm_scr := wl_carve_scr hma
      rw [hsc_a] at hm_scr
      clear hma
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_new pk' hpk_eq _ hm_new
          let scr' := vsa.scratch_buf.set (ctrl_off.toNat + 7)
            (BitVec.setWidth 32 (ht_sz_o <<< 1#64))
          let vs' := vsa.set .scratch_buf scr'
          have hm' : EvHeap ha hp vs' R m_new := by
            have hm_p : EvHeap (ha.set_res_sz ha.res_sz) hp vs' R m_new :=
              wl_pack_set_scr (by
                dsimp only [FullHdr.At]
                rw [wl_set_res_sz_self ha, hsc_a]
                rw [hpk_eq, show (ht_sz_o <<< (1 : Nat)) = ht_sz_o <<< 1#64 from by simp]
                  at hm_new
                framecalc using hm_new)
            simpa [wl_set_res_sz_self ha] using hm_p
          have hno7 : ∀ idx, idx ≠ ctrl_off.toNat + 7 → scr'[idx]? = vsa.scratch_buf[idx]? :=
            fun idx hne => List.getElem?_set_ne (Ne.symm hne)
          have hpre7 : ∀ idx < g_len.toNat, scr'[idx]? = vsa.scratch_buf[idx]? :=
            fun idx hi => hno7 idx (by have := hoka.2.2.1.2.2.1; omega)
          have hun7 : ∀ a, a ≠ .scratch_buf → vs' a = vsa a :=
            fun a hne => ArrVals.get_set_ne vsa hne scr'
          have hlen' : ArrLensOk ha congEvalGateArrs vs' := fun a hmem => by
            by_cases hsa : a = .scratch_buf
            · subst hsa
              change vs'.scratch_buf.length = ha.scratch_cap.toNat
              rw [show vs'.scratch_buf = scr' from ArrVals.get_set_self vsa .scratch_buf scr']
              exact hct.2.2.2.2.1
            · rw [hun7 a hsa]; exact hoka.1.arr_lens a hmem
          have hcore' := cg_congDenseCore_congr hoka.1.core rfl rfl rfl rfl rfl
            hoka.1.core.cur_level_zero rfl rfl hoka.1.core.witness.inconsistent_sound
            (hun7 .values (by decide)) (hun7 .level (by decide)) (hun7 .reason (by decide))
            (hun7 .trail (by decide)) (hun7 .trail_pos (by decide))
            (hun7 .frame_trail (by decide)) (hun7 .arena (by decide))
            (hun7 .watch_vec (by decide)) (hun7 .watch_stk (by decide))
          have hclr' : CongLitMarksClear ha.max_vars.toNat vs'.lit_mark := by
            rw [show vs'.lit_mark = vsa.lit_mark from hun7 .lit_mark (by decide)]; exact hoka.2.1
          have hrefs' : arenaClauseRefs vs'.arena ha.arena_len.toNat =
              arenaClauseRefs vs0.arena h0.arena_len.toNat := by
            rw [show vs'.arena = vsa.arena from hun7 .arena (by decide)]; exact hoka.1.arena_refs
          have hrepr' : CongReprInv F_cur (2 * ha.cur_vars.toNat) vs'.repr := by
            rw [show vs'.repr = vsa.repr from hun7 .repr (by decide)]; exact hoka.1.repr_inv
          have hsb' : vs'.scratch_buf = scr' := ArrVals.get_set_self vsa .scratch_buf scr'
          refine ⟨ha, vs', hct.1, hct.2.1, hct.2.2.1, hscp_a ▸ hct.2.2.2.1, hreh_le,
            ⟨hlen', hcore', hoka.1.hdr, hrefs', hrepr'⟩, hclr',
            hsb' ▸ hct.2.2.2.2.2,
            hsb' ▸ congGateSeqOk_frame_slice (fun idx _ hi => hpre7 idx hi) hoka.2.2.2.1, ?_,
            fun heq => ⟨(hta_eq heq).1, by
              rw [hsb', hno7 (ctrl_off.toNat + 5) (by omega)]; exact (hta_eq heq).2⟩, hm'⟩
          rw [hsb']
          refine ⟨hoka.2.2.2.2.2.1, hoka.2.2.2.2.2.2.1, hoka.2.2.2.2.2.2.2.1,
            fun b hb => by
              rcases hoka.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, _⟩
              rw [hno7 _ (by omega)]; exact hoka.2.2.2.2.2.2.2.2.1 b hb,
            fun nd hn1 hn2 hm3 => by
              have := hoka.2.2.2.2.2.2.1
              rw [hno7 nd (by omega), hno7 (nd + 1) (by omega), hno7 (nd + 2) (by omega)]
              obtain ⟨g1, g2, g3, g4, g5⟩ := hoka.2.2.2.2.2.2.2.2.2 nd hn1 hn2 hm3
              exact ⟨g1, congGateAt_frame hpre7 g2, congGateInSeq_frame hpre7 g3, g4, g5⟩⟩
    · have hdg_f : dg = false := by cases dg <;> first | rfl | cases hdg_t rfl
      subst hdg_f
      have hrf := hdf rfl
      have hr1_n : (rehashes_o + 1#64).toNat = rehashes_o.toNat + 1 := by bv_omega
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨ha, vsa, hht_pos, hht_max, hht_bnd, hht_cap,
            by rw [show (rehashes_o + 1 : BitVec 64).toNat = rehashes_o.toNat + 1 from hr1_n]
               omega,
            hoka.1, hoka.2.1, hoka.2.2.1, hoka.2.2.2.1, hoka.2.2.2.2.2, hta_eq, hma⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
