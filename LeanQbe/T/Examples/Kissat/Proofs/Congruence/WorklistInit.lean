/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Worklist Relink & Init-Phase Helpers (`Proofs.Congruence.WorklistInit`)

FrameCalc V2 WP proofs (`wl_relink_step`, `wl_init_step_wp`) factored out of
`kissat_congruence_worklist_wp` so every file and declaration remains modular and compact.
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

private theorem wl_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

/-! ## 1. Occurrence Relink Step (`wl_relinkExpr` / `wl_relink_step`) -/

@[expose] public def wl_relinkExpr {V : Ty → Type} {L : List Ty → Type}
    (reprPtr scrPtr bktOff : V i64) (occU nd rawLit : V i32) (J : L []) :
    Expr V L [i64] :=
  .call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
    (.var reprPtr, (.var rawLit, ())) fun p =>
  .let_ ⟨.lshr i32, (.var p.fst, (.imm 1, ()))⟩ fun p =>
  .let_ ⟨.sub i32, (.var occU, (.imm 1, ()))⟩ fun q1 =>
  .let_ ⟨.and i32, (.var p.fst, (.var q1.fst, ()))⟩ fun p =>
  .let_ ⟨.zext 32 64, (.var nd, ())⟩ fun q2 =>
  .let_ ⟨.add i64, (.var q2.fst, (.imm 2, ()))⟩ fun q3 =>
  .let_ ⟨.mul i64, (.var q3.fst, (.imm 4, ()))⟩ fun q4 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var q4.fst, ()))⟩ fun q5 =>
  .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun q6 =>
  .let_ ⟨.add i64, (.var bktOff, (.var q6.fst, ()))⟩ fun q7 =>
  .let_ ⟨.mul i64, (.var q7.fst, (.imm 4, ()))⟩ fun q8 =>
  .let_ ⟨.add i64, (.var scrPtr, (.var q8.fst, ()))⟩ fun q9 =>
  .load i32 (.var q9.fst) fun ld => .store (t := i32) (.var ld) (.var q5.fst) (
  .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
  .let_ ⟨.add i64, (.var bktOff, (.var p.fst, ()))⟩ fun p =>
  .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
  .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
  .store (t := i32) (.var nd) (.var p.fst) (.jump J ()))

public theorem wl_relink_step (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 hj : FullHdr} {vs0 vsj : ArrVals} {hp : BitVec 64} {mj : Mem 64}
    {nd raw_lit : BitVec 32} {R : Mem 64 → Prop}
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ occ_bkt = 2 ^ p)
    (hnd_lo : g_len ≤ nd.toNat) (hnd2 : nd.toNat + 2 < occ_end)
    (hm3 : (nd.toNat - g_len) % 3 = 0) (hrl_lt : raw_lit.toNat < 2 * hj.cur_vars.toNat)
    (hokj : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz occ_end h0 hj vs0 vsj)
    (hmj : EvHeap hj hp vsj R mj)
    {Q : Post [i64]} {X : XPost} {J : Cont []}
    (hJ : ∀ m', (∃ h' vs', WlStOk F0 F_cur g_len ctrl_off occ_bkt
      bkt_off inq_off q_off ht_off ht_sz occ_end h0 h' vs0 vs' ∧
      EvHeap h' hp vs' R m') → J () m') :
    wp Γ Q X (wl_relinkExpr h0.repr h0.scratch_buf (BitVec.ofNat 64 bkt_off)
      (BitVec.ofNat 32 occ_bkt) nd raw_lit J) mj := by
  have hsc := hokj.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hstj := hokj.1
  have hlay_j := hokj.2.2.1
  have hseq_j := hokj.2.2.2.1
  have hht_j := hokj.2.2.2.2.1
  have hocc_j := hokj.2.2.2.2.2
  have hscrl_j : vsj.scratch_buf.length = hj.scratch_cap.toNat :=
    hstj.arr_lens .scratch_buf (by decide)
  have hscp_eq := wl_scap_congr hstj.hdr.cfg
  have hsc_eq := wl_scr_congr hstj.hdr.cfg
  have hrp_eq := wl_repr_congr hstj.hdr.cfg
  have hm_rp := wl_carve_repr hmj
  rw [hrp_eq] at hm_rp
  clear hmj
  unfold wl_relinkExpr
  c0_hcall hFind
  refine ⟨F_cur, 2 * hj.cur_vars.toNat, vsj.repr, _, hstj.repr_inv, hrl_lt, hm_rp,
    fun dst repr_r mr hrl_r hrepr_r _ _ _ hmr => ?_⟩
  rw [← hrp_eq] at hmr
  have hmr' := wl_pack_set_repr hmr
  have hokr := wlStOk_with_repr hokj (hrl_r.trans (hstj.arr_lens .repr (by decide))) hrepr_r
  let vs_r := vsj.set .repr repr_r
  have hsb_r : vs_r.scratch_buf = vsj.scratch_buf :=
    ArrVals.get_set_ne (a := .repr) (b := .scratch_buf) vsj (by decide) repr_r
  let b_dst := (dst >>> 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
  have hbd_lt : b_dst.toNat < occ_bkt := by
    dsimp only [b_dst]; rw [cong_and_sub1_u32_eq_mod hopow]; exact Nat.mod_lt _ ho_pos
  have hlay_r := hlay_j
  rcases hlay_r with ⟨_, _, _, _, _, _, _, _, _, _, _, ho_max, _, _,
    hcq, hqi, hib, hbh, hht_cap, _⟩
  unfold congOccBktMax at ho_max
  have hnd2_n : (BitVec.setWidth 64 nd + 2#64).toNat = nd.toNat + 2 := by bv_omega
  have hbd_n : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 b_dst).toNat =
      bkt_off + b_dst.toNat := by bv_omega
  have hocc_c := hocc_j.2.1
  have hco_cap := hlay_j.1
  have hnd2_arr : (BitVec.setWidth 64 nd + 2#64).toNat < vsj.scratch_buf.length := by
    rw [hnd2_n, hscrl_j]; omega
  have hbd_arr0 : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 b_dst).toNat <
      vsj.scratch_buf.length := by
    rw [hbd_n, hscrl_j]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbd_lt bkt_off)
      (Nat.le_trans hbh (Nat.le_trans (Nat.le_add_right _ _) hht_cap))
  have hpres := wl_relink_pres hsc hlay_j hscrl_j hseq_j hht_j hocc_j hnd_lo hnd2 hm3 hbd_lt
  have hm_sc_r := wl_carve_scr hmr'
  rw [hsc_eq, hsb_r] at hm_sc_r
  clear hmr hmr'
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pk1 hpk1 _ _ m_new pk2 hpk2 _ hm_new
      subst pk1; subst pk2
      let idx_b := (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
        (dst >>> OfNat.ofNat 1 &&& BitVec.ofNat 32 occ_bkt - 1)).toNat
      have heq : idx_b = bkt_off + b_dst.toNat := hbd_n
      have hbd_arr : idx_b < vsj.scratch_buf.length := hbd_arr0
      have hb_get : vsj.scratch_buf[idx_b]'hbd_arr =
          vsj.scratch_buf[bkt_off + b_dst.toNat]?.getD 0xFFFFFFFF#32 := by
        rw [wl_getElem_congr heq hbd_arr (by rw [hscrl_j]; omega),
          List.getElem?_eq_getElem (by rw [hscrl_j]; omega), Option.getD_some]
      let scr_rel := (vsj.scratch_buf.set (nd.toNat + 2)
        (vsj.scratch_buf[bkt_off + b_dst.toNat]?.getD 0xFFFFFFFF#32)).set
        (bkt_off + b_dst.toNat) (BitVec.ofNat 32 nd.toNat)
      have hscr_eq_new : ((vsj.scratch_buf.set (BitVec.setWidth 64 nd + 2).toNat
          (vsj.scratch_buf[idx_b]'hbd_arr)).set idx_b nd) = scr_rel := by
        rw [hb_get, show (BitVec.setWidth 64 nd + 2 : BitVec 64).toNat = nd.toNat + 2 from hnd2_n,
          heq]
        dsimp only [scr_rel]
        congr 1
        bv_omega
      have hok_rel := wlStOk_with_scr (rs' := hj.res_sz) hokr (hsb_r ▸ hpres.1)
        (hsb_r ▸ hpres.2.1) (hsb_r ▸ hpres.2.2.1) (hsb_r ▸ hpres.2.2.2.1)
        (hsb_r ▸ hpres.2.2.2.2)
      rw [wl_set_res_sz_self hj] at hok_rel
      have hm_rel : EvHeap hj hp (vs_r.set .scratch_buf scr_rel) R m_new := by
        have hm_p : EvHeap (hj.set_res_sz hj.res_sz) hp (vs_r.set .scratch_buf scr_rel) R m_new :=
          wl_pack_set_scr (by
            dsimp only [FullHdr.At]
            rw [wl_set_res_sz_self hj, hsc_eq, ← hscr_eq_new]
            framecalc using hm_new)
        simpa [wl_set_res_sz_self hj] using hm_p
      exact ⟨hj, vs_r.set .scratch_buf scr_rel, hok_rel, hm_rel⟩

/-! ## 2. Worklist Init-Phase Step (`wl_initStepExpr` / `wl_init_step_wp`) -/

@[expose] public def wl_initStepExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr reprPtr : V i64) (occU : V i32)
    (bktOff htOff htSz gLen ctrlOff tlim occEnd ticks g : V i64)
    (Jp2 : L []) (ih1 : L [i64, i64, i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var g, (.var gLen, ()))⟩ fun v53 =>
  .jnz (.var v53.fst) (
    .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun v54 =>
    .load i64 (.var v54.fst) fun ld55 =>
    .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld55, (.imm 0, ()))⟩ fun v56 =>
    .jnz (.var v56.fst) (
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var ticks, (.var tlim, ()))⟩ fun v57 =>
      .jnz (.var v57.fst) (
        .let_ ⟨.add i64, (.var g, (.imm 1, ()))⟩ fun v58 =>
        .let_ ⟨.mul i64, (.var v58.fst, (.imm 4, ()))⟩ fun v59 =>
        .let_ ⟨.add i64, (.var scrPtr, (.var v59.fst, ()))⟩ fun v60 =>
        .load i32 (.var v60.fst) fun ld61 =>
        .group (sig := [[i32]]) (fun _J62 => .cons (fun arity =>
          .group (sig := [[i32]]) (fun _J64 => .cons (fun stride =>
            .let_ ⟨.add i64, (.var g, (.imm 2, ()))⟩ fun v66 =>
            .let_ ⟨.zext 32 64, (.var stride.fst, ())⟩ fun v67 =>
            .let_ ⟨.add i64, (.var v66.fst, (.var v67.fst, ()))⟩ fun v68 =>
            .let_ ⟨.add i64, (.var ticks, (.imm 2, ()))⟩ fun v69 =>
            .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
              "kissat_congruence_eval_gate"
              (.var hp, (.var g, (.var htOff, (.var htSz, (.imm 2, (.var ctrlOff, ()))))))
              fun v70 =>
            .let_ ⟨.and i64, (.var v70.fst, (.imm 2, ()))⟩ fun v71 =>
            .let_ ⟨.cmp .ne i64 .bool rfl, (.var v71.fst, (.imm 0, ()))⟩ fun v72 =>
            .jnz (.var v72.fst) (.ret (.imm 20, ())) (
              .group (sig := [[i64]]) (fun _J73 => .cons (fun occ_e' =>
                .jump ih1 (.var occ_e'.fst, (.var v69.fst, (.var v68.fst, ())))) .nil)
              fun J73 =>
              .let_ ⟨.and i64, (.var v70.fst, (.imm 4, ()))⟩ fun v74 =>
              .let_ ⟨.cmp .ne i64 .bool rfl, (.var v74.fst, (.imm 0, ()))⟩ fun v75 =>
              .jnz (.var v75.fst) (
                .let_ ⟨.zext 32 64, (.var arity.fst, ())⟩ fun v76 =>
                .let_ ⟨.add i64, (.imm 1, (.var v76.fst, ()))⟩ fun v77 =>
                .let_ ⟨.mul i64, (.var v77.fst, (.imm 3, ()))⟩ fun v78 =>
                .let_ ⟨.add i64, (.var occEnd, (.var v78.fst, ()))⟩ fun v79 =>
                .let_ ⟨.cmp .ule i64 .bool rfl, (.var v79.fst, (.var ctrlOff, ()))⟩ fun v80 =>
                .jnz (.var v80.fst) (
                  .let_ ⟨.add i64, (.var g, (.imm 1, ()))⟩ fun v81 =>
                  .let_ ⟨.mul i64, (.var v81.fst, (.imm 4, ()))⟩ fun v82 =>
                  .let_ ⟨.add i64, (.var scrPtr, (.var v82.fst, ()))⟩ fun v83 =>
                  .load i32 (.var v83.fst) fun ld84 =>
                  .group (sig := [[i32]]) (fun _J85 => .cons (fun ar_post =>
                    wl_push_gateExpr reprPtr scrPtr occU bktOff occEnd g ar_post.fst J73.fst)
                    .nil) fun J85 =>
                  .let_ ⟨.lshr i32, (.var ld84, (.imm 28, ()))⟩ fun v86 =>
                  .let_ ⟨.cmp .eq i32 .bool rfl, (.var v86.fst, (.imm 3, ()))⟩ fun v87 =>
                  .jnz (.var v87.fst)
                    (.let_ ⟨.and i32, (.var ld84, (.imm 268435455, ()))⟩ fun v88 =>
                      .jump J85.fst (.var v88.fst, ()))
                    (.let_ ⟨.and i32, (.var ld84, (.imm 255, ()))⟩ fun v88 =>
                      .jump J85.fst (.var v88.fst, ()))
                ) (.jump J73.fst (.var occEnd, ()))
              ) (.jump J73.fst (.var occEnd, ()))
            )
          ) .nil) fun J64 =>
          .let_ ⟨.and i32, (.var ld61, (.imm 0x08000000, ()))⟩ fun v65 =>
          .let_ ⟨.cmp .ne i32 .bool rfl, (.var v65.fst, (.imm 0, ()))⟩ fun v66 =>
          .jnz (.var v66.fst) (.jump J64.fst (.imm 3, ())) (.jump J64.fst (.var arity.fst, ()))
        ) .nil) fun J62 =>
        .let_ ⟨.lshr i32, (.var ld61, (.imm 28, ()))⟩ fun v63 =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var v63.fst, (.imm 3, ()))⟩ fun v64 =>
        .jnz (.var v64.fst)
          (.let_ ⟨.and i32, (.var ld61, (.imm 268435455, ()))⟩ fun v65 =>
            .jump J62.fst (.var v65.fst, ()))
          (.let_ ⟨.and i32, (.var ld61, (.imm 255, ()))⟩ fun v65 =>
            .jump J62.fst (.var v65.fst, ()))
      ) (.jump Jp2 ())
    ) (.jump Jp2 ())
  ) (.jump Jp2 ())

public theorem wl_init_step_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {hp g_len ctrl_off tlim occ_end ticks g : BitVec 64} {m1 : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {Jp2 : Cont []} {ih1 : Cont [i64, i64, i64]}
    (hg_pos : 0 < g_len.toNat) (hht_pos : 0 < ht_sz) (hht_bnd : ht_sz ≤ congHashMaxSz)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (ho_pos : 0 < occ_bkt)
    (hopow : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ occ_bkt = 2 ^ p) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hhs_n : (BitVec.ofNat 64 ht_sz).toNat = ht_sz)
    (_hg_le : g.toNat ≤ g_len.toNat) (hoe_lo : g_len.toNat ≤ occ_end.toNat)
    (hoe_hi : occ_end.toNat ≤ ctrl_off.toNat) (hoe_m3 : (occ_end.toNat - g_len.toNat) % 3 = 0)
    (_htk_le : ticks.toNat ≤ tlim.toNat + 1)
    (hin_g1 : g.toNat < g_len.toNat →
      CongGateInSeq vs1.scratch_buf g_len.toNat g.toNat 0)
    (hok_1 : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
      ht_off ht_sz occ_end.toNat h0 h1 vs0 vs1)
    (hm1 : EvHeap h1 hp vs1 R m1)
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
    (hJp2 : Jp2 () m1)
    (hih1 : ∀ (occ_e' ticks' g' : BitVec 64) me,
      g'.toNat ≤ g_len.toNat → g_len.toNat ≤ occ_e'.toNat → occ_e'.toNat ≤ ctrl_off.toNat →
      (occ_e'.toNat - g_len.toNat) % 3 = 0 → ticks'.toNat ≤ tlim.toNat + 1 →
      (g'.toNat < g_len.toNat →
        ∃ he vse, WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 he vs0 vse ∧
          CongGateInSeq vse.scratch_buf g_len.toNat g'.toNat 0 ∧ EvHeap he hp vse R me) →
      (¬ g'.toNat < g_len.toNat →
        ∃ he vse, WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
          ht_off ht_sz occ_e'.toNat h0 he vs0 vse ∧ EvHeap he hp vse R me) →
      g_len.toNat - g'.toNat < g_len.toNat - g.toNat →
      ih1 (occ_e', ticks', g', ()) me) :
    wp Γ Q X (wl_initStepExpr hp h0.scratch_buf h0.repr (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 ht_sz)
      g_len ctrl_off tlim occ_end ticks g Jp2 ih1) m1 := by
  have hsc := hok_1.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have ⟨hst_1, _, hlay_1, hseq_1, hht_1, hocc_1⟩ := hok_1
  have hscrl_1 : vs1.scratch_buf.length = h1.scratch_cap.toNat :=
    hst_1.arr_lens .scratch_buf (by decide)
  have hscp_1 := wl_scap_congr hst_1.hdr.cfg
  have hsc_1 := wl_scr_congr hst_1.hdr.cfg
  have hrp_1 := wl_repr_congr hst_1.hdr.cfg
  unfold wl_initStepExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      have htk_lt : ticks.toNat < tlim.toNat := hc
      have hg_lt : g.toNat < g_len.toNat := by assumption
      have hin_1 := hin_g1 hg_lt
      have hgat_1 := congGateSeqOk_at_of_inSeq hseq_1 hin_1
      have ⟨lhs0, mw1, hscr_g, hscr_g1, hlhs0_lt, hbd_g, hle_st, _, _, hflag_g, _, _⟩ := hgat_1
      have hg1_n : (g + 1#64).toNat = g.toNat + 1 := by bv_omega
      have hg1_arr : (g + 1#64).toNat < vs1.scratch_buf.length := by
        rw [hg1_n, hscrl_1, hscp_1]; omega
      have hs1_g1 : vs1.scratch_buf[(g + 1#64).toNat]'hg1_arr = mw1 := by
        apply Option.some.inj; rw [← List.getElem?_eq_getElem hg1_arr, hg1_n, hscr_g1]
      have hg1_arr' : g.toNat + 1 < vs1.scratch_buf.length := by rw [← hg1_n]; exact hg1_arr
      have hs1_g1' : vs1.scratch_buf[g.toNat + 1]'hg1_arr' = mw1 := by
        rw [wl_getElem_congr hg1_n.symm hg1_arr' hg1_arr, hs1_g1]
      have hm_scr := wl_carve_scr hm1
      rw [hsc_1] at hm_scr
      clear hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group
            (fun (arity, ()) ma_1 => ma_1 = m1 ∧
              arity.toNat = congGateArity mw1 ∧ arity.toNat ≤ g_len.toNat)
            (fun _ ⟨arity, ⟨⟩⟩ ma_1 ⟨hma_1, har_eq, har_le⟩ => by
              subst hma_1
              refine wp_join_group
                (fun (stride, ()) ms_1 => ms_1 = ma_1 ∧
                  stride.toNat = congGateStride mw1 ∧ stride.toNat ≤ g_len.toNat)
                (fun _ ⟨stride, ⟨⟩⟩ ms_1 ⟨hms_1, hstr_eq, hstr_le⟩ => by
                  subst hms_1
                  have htk_63 : ticks.toNat < 2 ^ 63 - 1 := Nat.lt_of_lt_of_le htk_lt htlim_le
                  have htk2_n : (ticks + 2#64).toNat = ticks.toNat + 2 := by bv_omega
                  have hng : (g + 2#64 + BitVec.setWidth 64 stride).toNat =
                      g.toNat + 2 + stride.toNat := by bv_omega
                  have hm_mw : vs1.scratch_buf[g.toNat + 1]?.getD 0#32 = mw1 := by
                    rw [hscr_g1, Option.getD_some]
                  have hmin_st := (congGateAt_min_step hgat_1).1
                  rw [hm_mw] at hmin_st
                  have hgh'_le : (g + 2#64 + BitVec.setWidth 64 stride).toNat ≤ g_len.toNat := by
                    rw [hng, hstr_eq]; exact hbd_g
                  rw [← hsc_1] at hm_scr
                  have hm1_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr)
                  clear hm_scr
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      c0_hcall hEval
                      refine ⟨congAndArityMax, F0, F_cur, h1, vs1, vs1.scratch_buf, g_len.toNat,
                        R, Nat.le_refl _, hst_1.arr_lens, hst_1.core, hok_1.2.1, hst_1.repr_inv,
                        by rw [hhs_n]; exact hht_pos,
                        by rw [hhs_n]; exact Nat.lt_of_le_of_lt hht_bnd (by decide), hg_lt,
                        by rw [hho_n]; exact hg_ht_le,
                        by rw [hho_n, hhs_n, hscp_1]; exact hht_cap, fun _ _ => rfl, hgat_1, hseq_1,
                        hin_1, by rw [hho_n, hhs_n]; exact hht_1,
                        Or.inr ⟨occ_bkt, bkt_off, inq_off, q_off,
                          by rw [hho_n, hhs_n]; exact hlay_1⟩,
                        hm1_pack, ?_⟩
                      intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj hexj
                        hdlj hdj hrefsj hreprj hprefj hseqj hstrj hne2 hhtj hqj hfrj he2u hmj
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hstj : CongCoreState F0 F_cur congEvalGateArrs h0 hj vs0 vsj :=
                              ⟨hlenj, hcorej, hst_1.hdr.trans ⟨hcfgj, hcvj, hflj, harj, htpj,
                                hmcj, hexj, hdlj, hdj⟩, hrefsj.trans hst_1.arena_refs, hreprj⟩
                            exact hQ 20#64 hj vsj mj hstj.hdr.cfg hstj.arr_lens hstj.core hclrj
                              hstj.hdr.cur_vars hstj.hdr.fuel hstj.hdr.arena_len hstj.hdr.tmp_len
                              hstj.hdr.min_clr_len hstj.hdr.extend_len hstj.hdr.delayed_len
                              hstj.hdr.d_eq hstj.arena_refs hstj.repr_inv (Or.inr rfl)
                              (fun _ => he2u hc) hmj
                        · ftactic =>
                            rw [hho_n, hhs_n] at hhtj hqj
                            have hokj := wlStOk_of_eval hok_1 (by rw [hscp_1]; exact hc_cap) hin_1
                              hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj hexj hdlj hdj hrefsj
                              hreprj hprefj hseqj hstrj hhtj hqj
                              fun idx h1 h2 hdis =>
                                ⟨(hfrj (by simpa using hc) idx h1 (hho_n.symm ▸ h2) hdis).1,
                                 fun o b i q hl => (hfrj (by simpa using hc) idx h1
                                   (hho_n.symm ▸ h2) hdis).2 o b i q
                                   (hho_n.symm ▸ hhs_n.symm ▸ hl)⟩
                            have hin_gj :=
                              congGateInSeq_replace_gate hseq_1 hin_1 hprefj hstrj hin_1
                            have hscrl_j : vsj.scratch_buf.length = hj.scratch_cap.toNat :=
                              hlenj .scratch_buf (by decide)
                            have hscp_j := wl_scap_congr hokj.1.hdr.cfg
                            have hsc_j := wl_scr_congr hokj.1.hdr.cfg
                            refine wp_join_group
                              (fun (occ_e', ()) me => ∃ he vse, g_len.toNat ≤ occ_e'.toNat ∧
                                occ_e'.toNat ≤ ctrl_off.toNat ∧
                                (occ_e'.toNat - g_len.toNat) % 3 = 0 ∧
                                (∀ idx < g_len.toNat,
                                  vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
                                CongGateInSeq vse.scratch_buf g_len.toNat g.toNat 0 ∧
                                WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
                                  q_off ht_off ht_sz occ_e'.toNat h0 he vs0 vse ∧
                                EvHeap he hp vse R me)
                              (fun _ ⟨occ_e', ⟨⟩⟩ me ⟨he, vse, hoe_lo', hoe_hi', hoe_m3',
                                  hse_pre, hin_ge, hoke', hme'⟩ => by
                                c0_hsteps!
                                exact hih1 occ_e' (ticks + 2#64)
                                  (g + 2#64 + BitVec.setWidth 64 stride) me
                                  hgh'_le hoe_lo' hoe_hi' hoe_m3' (by rw [htk2_n]; omega)
                                  (fun hlt' => ⟨he, vse, hoke',
                                    congGateInSeq_step_prefix (by omega) hlt' (by
                                      have hpre1 :
                                          vsj.scratch_buf[g.toNat + 1]?.getD 0#32 =
                                          vse.scratch_buf[g.toNat + 1]?.getD 0#32 :=
                                        congrArg (fun x => x.getD 0#32)
                                          (hse_pre (g.toNat + 1) (by omega)).symm
                                      rw [hng, hstr_eq, ← hpre1, hstrj,
                                        ← hm_mw]) hin_ge, hme'⟩)
                                  (fun _ => ⟨he, vse, hoke', hme'⟩)
                                  (by rw [hng, hstr_eq]
                                      exact Nat.sub_lt_sub_left hg_lt (by omega)))
                              (fun _ hJocc => by
                                have hm_scr_j := wl_carve_scr hmj
                                rw [hsc_j] at hm_scr_j
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hfit : occ_end.toNat + (1 + arity.toNat) * 3 ≤
                                          ctrl_off.toNat := hc
                                      have hgat_j := congGateSeqOk_at_of_inSeq hseqj hin_gj
                                      have ⟨_, mw_j, _, hscrj_g1, _, hbd_gj, hle_stj, _⟩ := hgat_j
                                      have hg1_j_arr : (g + 1#64).toNat <
                                          vsj.scratch_buf.length := by
                                        rw [hg1_n, hscrl_j, hscp_j]; omega
                                      have hsj_g1 : vsj.scratch_buf[(g + 1#64).toNat]'hg1_j_arr =
                                          mw_j := by
                                        apply Option.some.inj
                                        rw [← List.getElem?_eq_getElem hg1_j_arr, hg1_n, hscrj_g1]
                                      have hg1_j_arr' : g.toNat + 1 < vsj.scratch_buf.length := by
                                        rw [← hg1_n]; exact hg1_j_arr
                                      have hsj_g1' : vsj.scratch_buf[g.toNat + 1]'hg1_j_arr' =
                                          mw_j := by
                                        rw [wl_getElem_congr hg1_n.symm hg1_j_arr' hg1_j_arr,
                                          hsj_g1]
                                      have harj_le : congGateArity mw_j ≤ arity.toNat := by
                                        rw [har_eq]
                                        by_cases ht2 : (mw1 >>> 28) = 2#32
                                        · have hnf : (mw1 &&& 0x08000000#32) = 0#32 := by
                                            exact Classical.byContradiction fun hne => by
                                              have htag := (hflag_g hne).1
                                              have htw : (mw1 >>> 28).toNat = 2 :=
                                                congrArg BitVec.toNat ht2
                                              omega
                                          have hm_j : vsj.scratch_buf[g.toNat + 1]?.getD 0#32 =
                                              mw_j := by rw [hscrj_g1, Option.getD_some]
                                          rw [← congGateStride_eq_arity hnf, ← hm_mw, ← hstrj, hm_j]
                                          exact hle_stj
                                        · have hmeq := (hne2 (hm_mw.symm ▸ ht2) (g.toNat + 1)
                                            (by omega)).trans hscr_g1
                                          have heqw : mw_j = mw1 :=
                                            Option.some.inj (hscrj_g1.symm.trans hmeq)
                                          rw [heqw]; exact Nat.le_refl _
                                      rw [← hsc_j] at hm_scr_j
                                      have hmj_pack := ev_pack_single_heap (a := .scratch_buf)
                                        (by decide) (by simpa only [arrAtom] using hm_scr_j)
                                      clear hm_scr_j
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_group
                                            (fun (ar_post, ()) ma_p => ma_p = mj ∧
                                              ar_post.toNat = congGateArity mw_j ∧
                                              ar_post.toNat ≤ arity.toNat)
                                            (fun _ ⟨ar_post, ⟨⟩⟩ ma_p ⟨hma_p, harp_eq, harp_le⟩ =>
                                              by
                                              subst hma_p
                                              exact wl_push_gate_wp Γ hFind hc_cap
                                                ho_pos hopow hg_lt hin_gj hscrj_g1 harp_eq
                                                (Nat.le_trans (Nat.add_le_add_left
                                                  (Nat.mul_le_mul_right 3
                                                    (Nat.add_le_add_left harp_le 1)) _) hfit)
                                                hoe_lo hoe_m3 hokj hmj_pack
                                                fun occ_e' me ⟨he, vse, h1, h2, h3, hpre, h4, h5⟩ =>
                                                  hJocc (occ_e', ()) me
                                                    ⟨he, vse, h1, h2, h3, hpre,
                                                     congGateInSeq_frame hpre hin_gj, h4, h5⟩)
                                            (fun _ _ => by
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have ht3 : (mw_j >>> 28) = 3#32 := by
                                                      simpa [hsj_g1'] using hc
                                                    rw [hsj_g1']
                                                    refine ⟨rfl,
                                                      (congGateArity_of_eq3 ht3).symm, ?_⟩
                                                    have har_m := (congGateArity_of_eq3 ht3).symm
                                                    change (mw_j &&& 0x0FFFFFFF#32).toNat ≤
                                                      arity.toNat
                                                    rw [har_m]; exact harj_le
                                                · ftactic =>
                                                    have hne3 : (mw_j >>> 28) ≠ 3#32 := fun h =>
                                                      hc (by simpa [hsj_g1'] using h)
                                                    rw [hsj_g1']
                                                    refine ⟨rfl,
                                                      (congGateArity_of_ne3 hne3).symm, ?_⟩
                                                    have har_m := (congGateArity_of_ne3 hne3).symm
                                                    change (mw_j &&& 0xFF#32).toNat ≤ arity.toNat
                                                    rw [har_m]; exact harj_le)
                                  · ftactic =>
                                      exact ⟨hj, vsj, hoe_lo, hoe_hi, hoe_m3, fun _ _ => rfl,
                                        hin_gj, hokj, hmj⟩
                                  · ftactic =>
                                      exact ⟨hj, vsj, hoe_lo, hoe_hi, hoe_m3, fun _ _ => rfl,
                                        hin_gj, hokj, hmj⟩))
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hfl : (mw1 &&& 0x08000000#32) ≠ 0#32 := by
                          simpa [hs1_g1'] using hc
                        refine ⟨rfl, (congGateStride_of_flag hfl).symm, ?_⟩
                        change 3 ≤ g_len.toNat
                        rw [congGateStride_of_flag hfl] at hbd_g; omega
                    · ftactic =>
                        have hnf : (mw1 &&& 0x08000000#32) = 0#32 := by
                          simpa [hs1_g1'] using hc
                        exact ⟨rfl, by rw [congGateStride_eq_arity hnf]; exact har_eq, har_le⟩))
            (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have ht3 : (mw1 >>> 28) = 3#32 := by simpa [hs1_g1'] using hc
                    rw [hs1_g1']
                    refine ⟨rfl, (congGateArity_of_eq3 ht3).symm, ?_⟩
                    have har_m := (congGateArity_of_eq3 ht3).symm
                    change (mw1 &&& 0x0FFFFFFF#32).toNat ≤ g_len.toNat
                    rw [har_m]; omega
                · ftactic =>
                    have hne3 : (mw1 >>> 28) ≠ 3#32 := fun h => hc (by simpa [hs1_g1'] using h)
                    rw [hs1_g1']
                    refine ⟨rfl, (congGateArity_of_ne3 hne3).symm, ?_⟩
                    have har_m := (congGateArity_of_ne3 hne3).symm
                    change (mw1 &&& 0xFF#32).toNat ≤ g_len.toNat
                    rw [har_m]; omega)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
