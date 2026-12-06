/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Worklist Extract WP Proof (`Proofs.Congruence.kissat_congruence_worklist_extract`)

Canonical V2 `Func.wp` proof for `kissat_congruence_worklist_extract` against
`congWorklistExtractSpec`. Zero `FullMem`, zero `Proof.*`, zero `public section`.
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
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Main Gate-Extraction Loop Sub-Expression & WP Theorem -/

private def wl_ext_mainLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp gLen ctrlOff tlim scrPtr : V i64) (occU : V i32)
    (bkt64 htOff tail64 htSzInit dummy : V i64) :
    Expr V L [i64] :=
  .group (sig := [[i64, i64, i64, i64, i64]]) (fun Js => .cons (fun p_47 =>
    .group (sig := [[]]) (fun _Js_1 => .cons (fun _p_48 =>
      .group (sig := [[i64]]) (fun _Js_2 => .cons (fun p => .ret (.var p.fst, ())) .nil)
      fun Js_2 =>
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p =>
      .load i64 (.var p.fst) fun ld =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p =>
      .jnz (.var p.fst) (.jump Js_2.fst (.imm 20, ())) (.jump Js_2.fst (.imm 1, ()))
    ) .nil) fun Js_1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_47.snd.snd.snd.snd.fst, (.var gLen, ()))⟩ fun p_48 =>
    .jnz (.var p_48.fst) (
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p_49 =>
      .load i64 (.var p_49.fst) fun ld_8 =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld_8, (.imm 0, ()))⟩ fun p_50 =>
      .jnz (.var p_50.fst) (
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_47.snd.snd.snd.fst, (.var tlim, ()))⟩ fun p_51 =>
        .jnz (.var p_51.fst) (
          .let_ ⟨.add i64, (.var p_47.snd.snd.snd.snd.fst, (.imm 1, ()))⟩ fun p_52 =>
          .let_ ⟨.mul i64, (.var p_52.fst, (.imm 4, ()))⟩ fun p_53 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_53.fst, ()))⟩ fun p_54 =>
          .load i32 (.var p_54.fst) fun ld_9 =>
          .group (sig := [[i32]]) (fun _Js_2 => .cons (fun p_55 =>
            .group (sig := [[i32]]) (fun _Js_3 => .cons (fun p_56 =>
              .let_ ⟨.add i64, (.var p_47.snd.snd.snd.snd.fst, (.imm 2, ()))⟩ fun p_57 =>
              .let_ ⟨.zext 32 64, (.var p_56.fst, ())⟩ fun p_58 =>
              .let_ ⟨.add i64, (.var p_57.fst, (.var p_58.fst, ()))⟩ fun p_59 =>
              .let_ ⟨.add i64, (.var p_47.snd.snd.snd.fst, (.imm 2, ()))⟩ fun p_60 =>
              .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                "kissat_congruence_eval_gate"
                (.var hp, (.var p_47.snd.snd.snd.snd.fst, (.var htOff, (.var p_47.fst,
                  (.imm 2, (.var ctrlOff, ())))))) fun p_61 =>
              .let_ ⟨.and i64, (.var p_61.fst, (.imm 2, ()))⟩ fun p_62 =>
              .let_ ⟨.cmp .ne i64 .bool rfl, (.var p_62.fst, (.imm 0, ()))⟩ fun p_63 =>
              .jnz (.var p_63.fst) (.ret (.imm 20, ())) (
                .group (sig := [[i64]]) (fun _Js_4 => .cons (fun p_64 =>
                  wl_ext_growRehashExpr hp scrPtr tlim htOff p_47.fst p_59.fst ctrlOff
                    p_64.fst p_60.fst p_47.snd.fst Js.fst) .nil) fun Js_4 =>
                wl_ext_pushBlockExpr scrPtr occU bkt64 tail64 ctrlOff
                  p_47.snd.snd.fst p_47.snd.snd.snd.snd.fst p_61.fst p_55.fst Js_4.fst)
            ) .nil) fun Js_3 =>
              .let_ ⟨.and i32, (.var ld_9, (.imm 134217728, ()))⟩ fun p =>
              .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
              .jnz (.var p.fst) (.jump Js_3.fst (.imm 3, ()))
                (.jump Js_3.fst (.var p_55.fst, ()))
          ) .nil) fun Js_2 =>
            .let_ ⟨.lshr i32, (.var ld_9, (.imm 28, ()))⟩ fun p =>
            .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
            .jnz (.var p.fst)
              (.let_ ⟨.and i32, (.var ld_9, (.imm 67108863, ()))⟩ fun p =>
                .jump Js_2.fst (.var p.fst, ()))
              (.let_ ⟨.and i32, (.var ld_9, (.imm 255, ()))⟩ fun p =>
                .jump Js_2.fst (.var p.fst, ()))
        ) (.jump Js_1.fst ())
      ) (.jump Js_1.fst ())
    ) (.jump Js_1.fst ())
  ) .nil) fun Js =>
    .jump Js.fst (.var htSzInit, (.var dummy, (.var gLen, (.imm 0, (.imm 0, ())))))

private theorem wl_ext_mainLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_0 : Nat}
    {h0 h_init : FullHdr} {vs0 vs_init : ArrVals}
    {hp g_len ctrl_off tlim dummy : BitVec 64} {m_init : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (hht_pos0 : 0 < ht_sz_0) (hht_bnd0 : ht_sz_0 < 2 ^ 30)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap0 : ht_off + ht_sz_0 ≤ h0.scratch_cap.toNat)
    (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hht0_n : (BitVec.ofNat 64 ht_sz_0).toNat = ht_sz_0)
    (_hbo_n : (BitVec.ofNat 64 bkt_off).toNat = bkt_off)
    (_hto_n : (BitVec.ofNat 64 tail_off).toNat = tail_off)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p)
    (hin0 : CongGateInSeq vs_init.scratch_buf g_len.toNat 0 0)
    (hc10_i : vs_init.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32)
    (hc11_i : vs_init.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hok_init : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz_0 g_len.toNat h0 h_init vs0 vs_init)
    (hm_init : EvHeap h_init hp vs_init R m_init)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len.toNat 0 →
      CongCtrlLayout h' vs'.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz' →
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
        g_len.toNat ht_off ht_sz' →
      (∃ occ_end, CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs'.scratch_buf) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (wl_ext_mainLoopExpr hp g_len ctrl_off tlim h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 64 ht_sz_0) dummy) m_init := by
  have hsc := hok_init.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscp_i := wl_scap_congr hok_init.1.hdr.cfg
  unfold wl_ext_mainLoopExpr
  refine wp_loop_inv
    (Inv := fun (ht_sz_m, _dm, occ_end_m, tk_m, g_m, ()) mm => ∃ hm vsm,
      0 < ht_sz_m.toNat ∧ ht_sz_m.toNat < 2 ^ 30 ∧
      ht_off + ht_sz_m.toNat ≤ h0.scratch_cap.toNat ∧
      g_len.toNat ≤ occ_end_m.toNat ∧ occ_end_m.toNat ≤ ctrl_off.toNat ∧
      (occ_end_m.toNat - g_len.toNat) % 3 = 0 ∧
      tk_m.toNat ≤ tlim.toNat + 1 ∧ g_m.toNat ≤ g_len.toNat ∧
      (g_m.toNat < g_len.toNat → CongGateInSeq vsm.scratch_buf g_len.toNat g_m.toNat 0) ∧
      vsm.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
      vsm.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz_m.toNat occ_end_m.toNat h0 hm vs0 vsm ∧
      EvHeap hm hp vsm R mm)
    (μ := fun (_, _, _, _, g_m, ()) _ => g_len.toNat - g_m.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨h_init, vs_init, by omega, by omega, by omega, Nat.le_refl _, hg_le,
            by simp, Nat.zero_le _, Nat.zero_le _, fun _ => hin0, hc10_i, hc11_i, ?_, hm_init⟩
          rw [hht0_n]; exact hok_init)
    (fun _ ⟨ht_sz_m, _dm, occ_end_m, tk_m, g_m, ⟨⟩⟩ mm
      ⟨hm, vsm, hht_pos, hht_bnd, hht_cap, hoe_lo, hoe_hi, hoe_m3, htk_le, hg_le_g, hin_gm,
        hc10_m, hc11_m, hok_m, hmm⟩ ih_main => ?_)
  have hst_m := hok_m.1
  have hscrl_m : vsm.scratch_buf.length = hm.scratch_cap.toNat :=
    hst_m.arr_lens .scratch_buf (by decide)
  have hscp_m := wl_scap_congr hst_m.hdr.cfg
  have hsc_m := wl_scr_congr hst_m.hdr.cfg
  have hsc_m0 : hm.scratch_cap.toNat < dimacsBound := by rw [hscp_m, ← hscp_i]; exact hsc
  unfold dimacsBound at hsc_m0
  have hc_cap_m : ctrl_off.toNat < hm.scratch_cap.toNat := by rw [hscp_m]; exact hc_cap
  refine wp_join_group (ts := [])
    (fun _ m_ex => m_ex = mm)
    (fun _ _ m_ex hm_ex => by
      subst hm_ex
      refine wp_join_group (ts := [i64])
        (fun (r, ()) mret => mret = m_ex ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
        (fun _ ⟨r, ⟨⟩⟩ mret ⟨hmret, hr, huns⟩ => by
          subst hmret
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ r hm vsm ht_sz_m.toNat mret hst_m.hdr.cfg hst_m.arr_lens hst_m.core
                hok_m.2.1 hst_m.hdr.cur_vars hst_m.hdr.fuel hst_m.hdr.arena_len hst_m.hdr.tmp_len
                hst_m.hdr.min_clr_len hst_m.hdr.extend_len hst_m.hdr.delayed_len hst_m.hdr.d_eq
                hst_m.arena_refs hst_m.repr_inv hok_m.2.2.2.1 hok_m.2.2.1 hok_m.2.2.2.2.1
                ⟨occ_end_m.toNat, hok_m.2.2.2.2.2⟩ hr huns hst_m.glue_used23_eq hmm)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ⟨rfl, Or.inr rfl, fun _ => cg_unsat_of_inconsistent hst_m.core.witness hc⟩
            · ftactic =>
                exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩))
    (fun _ _ => by
      have hm_scr := wl_carve_scr hmm
      rw [hsc_m] at hm_scr
      clear hmm
      sym =>
        fsteps_nogrp
        · ftactic =>
            have htk_lt : tk_m.toNat < tlim.toNat := hc
            have hgm_lt : g_m.toNat < g_len.toNat := by assumption
            have hin_g := hin_gm hgm_lt
            have hgat_g := congGateSeqOk_at_of_inSeq hok_m.2.2.2.1 hin_g
            have ⟨_, mw, _, _, hscr_g1, _, hbd_g, hle_st, _⟩ := hgat_g
            have hg1_n : (g_m + 1#64).toNat = g_m.toNat + 1 := by bv_omega
            have hg1_arr : (g_m + 1#64).toNat < vsm.scratch_buf.length := by
              rw [hg1_n, hscrl_m, hscp_m]; omega
            have hsm_g1 : vsm.scratch_buf[(g_m + 1#64).toNat]'hg1_arr = mw := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem hg1_arr, hg1_n, hscr_g1]
            have hg1_arr' : g_m.toNat + 1 < vsm.scratch_buf.length := by
              rw [← hg1_n]; exact hg1_arr
            have hsm_g1' : vsm.scratch_buf[g_m.toNat + 1]'hg1_arr' = mw := by
              rw [wl_getElem_congr hg1_n.symm hg1_arr' hg1_arr, hsm_g1]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i32])
                  (fun (arity, ()) ma_g => ma_g = mm ∧
                    arity.toNat = congGateArity mw ∧ arity.toNat ≤ g_len.toNat)
                  (fun _ ⟨arity, ⟨⟩⟩ ma_g ⟨hma_g, har_eq, har_le⟩ => by
                    subst hma_g
                    refine wp_join_group (ts := [i32])
                      (fun (stride, ()) ms_g => ms_g = ma_g ∧
                        stride.toNat = congGateStride mw ∧ stride.toNat ≤ g_len.toNat)
                      (fun _ ⟨stride, ⟨⟩⟩ ms_g ⟨hms_g, hstr_eq, hstr_le⟩ => by
                        subst hms_g
                        have hng : (g_m + 2#64 + BitVec.setWidth 64 stride).toNat =
                            g_m.toNat + 2 + stride.toNat := by bv_omega
                        have hm_mw : vsm.scratch_buf[g_m.toNat + 1]?.getD 0#32 = mw := by
                          rw [hscr_g1, Option.getD_some]
                        have hgm'_le : (g_m + 2#64 + BitVec.setWidth 64 stride).toNat ≤
                            g_len.toNat := by rw [hng, hstr_eq]; exact hbd_g
                        have htk2 : (tk_m + 2#64).toNat = tk_m.toNat + 2 := by
                          have := Nat.lt_of_lt_of_le htk_lt htlim_le; bv_omega
                        have htk2_le : (tk_m + 2#64).toNat ≤ tlim.toNat + 1 := by
                          rw [htk2]; omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rw [← hsc_m] at hm_scr
                            have hmm_pack := ev_pack_single_heap (a := .scratch_buf)
                              (by decide) (by simpa only [arrAtom] using hm_scr)
                            clear hm_scr
                            refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEval
                            refine ⟨congAndArityMax, F0, F_cur, hm, vsm, vsm.scratch_buf,
                              g_len.toNat, occ_bkt, bkt_off, tail_off, inq_off, q_off, R,
                              Nat.le_refl _, hst_m.arr_lens, hst_m.core, hok_m.2.1, hst_m.repr_inv,
                              hht_pos, hht_bnd, hgm_lt, by rw [hho_n]; exact hg_ht_le,
                              by rw [hho_n, hscp_m]; exact hht_cap, fun _ _ => rfl, hgat_g,
                              hok_m.2.2.2.1, hin_g, by rw [hho_n]; exact hok_m.2.2.2.2.1,
                              by rw [hho_n]; exact hok_m.2.2.1,
                              fun ⟨h1, _⟩ => by rw [hc10_m] at h1; simp at h1, hmm_pack, ?_⟩
                            intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj
                              hexj hdlj hdj hrefsj hreprj _stride0 hprefj hseqj hstrj har_le_j hhtj
                              hlayj hctrlj he2u hguj hmj
                            clear hc
                            have hctj := hctrlj
                            rw [hho_n] at hhtj hlayj hctj
                            have hokj := wlStOk_of_eval hok_m hin_g hcfgj hlenj hcorej hclrj hcvj
                              hflj harj htpj hmcj hexj hdlj hdj hrefsj hreprj hprefj hseqj hstrj
                              hhtj
                              hlayj hctj.2.2.2.2.2 hguj
                            have hin_gj := congGateInSeq_replace_gate hok_m.2.2.2.1 hin_g hprefj
                              hstrj hin_g
                            have hnext_in_j : (g_m + 2#64 + BitVec.setWidth 64 stride).toNat <
                                g_len.toNat →
                                CongGateInSeq vsj.scratch_buf g_len.toNat
                                  (g_m + 2#64 + BitVec.setWidth 64 stride).toNat 0 := fun hlt => by
                              dsimp only [_stride0] at hstrj
                              exact congGateInSeq_step_prefix (k0 := g_m.toNat) (by omega) hlt
                                (by rw [hng, hstr_eq, ← hm_mw, ← hstrj]) hin_gj
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hstj := hokj.1
                                  exact hQ 20#64 hj vsj ht_sz_m.toNat mj hstj.hdr.cfg hstj.arr_lens
                                    hstj.core hclrj hstj.hdr.cur_vars hstj.hdr.fuel
                                    hstj.hdr.arena_len hstj.hdr.tmp_len hstj.hdr.min_clr_len
                                    hstj.hdr.extend_len hstj.hdr.delayed_len hstj.hdr.d_eq
                                    hstj.arena_refs hstj.repr_inv hokj.2.2.2.1 hokj.2.2.1
                                    hokj.2.2.2.2.1 ⟨occ_end_m.toNat, hokj.2.2.2.2.2⟩
                                    (Or.inr rfl) (fun _ => he2u hc) hstj.glue_used23_eq hmj
                              · ftactic =>
                                  have hst_gr := hokj.1
                                  have hsc_gr := wl_scr_congr hst_gr.hdr.cfg
                                  have hscp_gr := wl_scap_congr hst_gr.hdr.cfg
                                  refine wp_join_group (ts := [i64])
                                    (fun (occ_e', ()) me => ∃ vse,
                                      g_len.toNat ≤ occ_e'.toNat ∧
                                      occ_e'.toNat ≤ ctrl_off.toNat ∧
                                      (occ_e'.toNat - g_len.toNat) % 3 = 0 ∧
                                      (∀ idx < g_len.toNat,
                                        vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
                                      (∀ a ≠ .scratch_buf, vse a = vsj a) ∧
                                      vse.scratch_buf[ctrl_off.toNat + 10]? =
                                        vsj.scratch_buf[ctrl_off.toNat + 10]? ∧
                                      vse.scratch_buf[ctrl_off.toNat + 11]? =
                                        vsj.scratch_buf[ctrl_off.toNat + 11]? ∧
                                      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off
                                        tail_off inq_off q_off ht_off ht_sz_m.toNat occ_e'.toNat
                                        h0 hj vs0 vse ∧
                                      EvHeap hj hp vse R me)
                                    (fun _ ⟨occ_e', ⟨⟩⟩ me ⟨vse, hoe_lo', hoe_hi', hoe_m3',
                                        hpre_e, _, hc10_e, hc11_e, hok_e, hme⟩ => by
                                      have hnext_in_e : (g_m + 2#64 +
                                          BitVec.setWidth 64 stride).toNat < g_len.toNat →
                                          CongGateInSeq vse.scratch_buf g_len.toNat
                                            (g_m + 2#64 + BitVec.setWidth 64 stride).toNat 0 :=
                                        fun hlt => congGateInSeq_frame hpre_e (hnext_in_j hlt)
                                      exact wl_ext_growRehash_wp Γ hEval hgm'_le hht_pos hht_bnd
                                        hg_ht_le hht_cap hc_cap htlim_le htk2_le hho_n hnext_in_e
                                        (by rw [hc10_e, hctj.2.2.2.1, hc10_m])
                                        (by rw [hc11_e, hctj.2.2.2.2.1, hc11_m]) hok_e hme hQ
                                        (fun mb ⟨ht_sz_b, _db, occ_b, ticks_b, ng_b, ⟨⟩⟩ hinv =>
                                          by
                                          rcases hinv with ⟨hb, vsb, hpos_b, hbnd_b, hcap_b, hocc_b,
                                            htkb, hng_b, hnxt_b, h10b, h11b, hokb, hmb⟩
                                          subst hocc_b hng_b
                                          exact ih_main (ht_sz_b, _db, occ_b, ticks_b,
                                            g_m + 2#64 + BitVec.setWidth 64 stride, ()) mb
                                            (by
                                              dsimp only
                                              rw [hng, hstr_eq]
                                              exact Nat.sub_lt_sub_left hgm_lt (by omega))
                                            ⟨hb, vsb, hpos_b, hbnd_b, hcap_b, hoe_lo', hoe_hi',
                                              hoe_m3', htkb, hgm'_le,
                                              hnxt_b, h10b, h11b, hokb, hmb⟩))
                                    (fun _ hJs =>
                                      wl_ext_pushBlock_wp Γ hc_cap ho_pos hopow hgm_lt
                                        hin_gj har_eq (by rw [← hm_mw]; exact har_le_j)
                                        hoe_lo hoe_hi hoe_m3 hokj hmj
                                        (fun occ_e' me h => hJs (occ_e', ()) me h)))
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hfl : (mw &&& 0x08000000#32) ≠ 0#32 := by
                                simpa [hsm_g1'] using hc
                              refine ⟨rfl, (congGateStride_of_flag hfl).symm, ?_⟩
                              change 3 ≤ g_len.toNat
                              rw [congGateStride_of_flag hfl] at hbd_g; omega
                          · ftactic =>
                              have hnf : (mw &&& 0x08000000#32) = 0#32 := by
                                simpa [hsm_g1'] using hc
                              exact ⟨rfl, by rw [congGateStride_eq_arity hnf]; exact har_eq,
                                har_le⟩))
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have ht3 : (mw >>> 28) = 3#32 := by simpa [hsm_g1'] using hc
                          rw [hsm_g1']
                          refine ⟨rfl, (congGateArity_of_eq3 ht3).symm, ?_⟩
                          have har_m := (congGateArity_of_eq3 ht3).symm
                          change (mw &&& 0x03FFFFFF#32).toNat ≤ g_len.toNat
                          rw [har_m]; omega
                      · ftactic =>
                          have hne3 : (mw >>> 28) ≠ 3#32 := fun h =>
                            hc (by simpa [hsm_g1'] using h)
                          rw [hsm_g1']
                          refine ⟨rfl, (congGateArity_of_ne3 hne3).symm, ?_⟩
                          have har_m := (congGateArity_of_ne3 hne3).symm
                          change (mw &&& 0xFF#32).toNat ≤ g_len.toNat
                          rw [har_m]; omega)
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => rfl)

/-! ## 2. Initialization Loops (`wl_ext_clearBkt`, `wl_ext_clearInq`) -/

private def wl_ext_clearBktExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr : V i64) (occ32 : V i32) (bkt64 tail64 : V i64)
    (kAfter : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ ⟨.zext 32 64, (.var occ32, ())⟩ fun p_1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.fst, (.var p_1.fst, ()))⟩ fun p_2 =>
    .jnz (.var p_2.fst)
      (.let_ ⟨.add i64, (.var bkt64, (.var p.fst, ()))⟩ fun p_3 =>
       .let_ ⟨.mul i64, (.var p_3.fst, (.imm 4, ()))⟩ fun p_4 =>
       .let_ ⟨.add i64, (.var scrPtr, (.var p_4.fst, ()))⟩ fun p_5 =>
       .store (t := i32) (.imm 4294967295) (.var p_5.fst)
         (.let_ ⟨.add i64, (.var tail64, (.var p.fst, ()))⟩ fun p_6 =>
          .let_ ⟨.mul i64, (.var p_6.fst, (.imm 4, ()))⟩ fun p_7 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_7.fst, ()))⟩ fun p_8 =>
          .store (t := i32) (.imm 4294967295) (.var p_8.fst)
            (.let_ ⟨.add i64, (.var p.fst, (.imm 1, ()))⟩ fun p =>
              .jump Js.fst (.var p.fst, ()))))
      kAfter) .nil) (fun Js => .jump Js.fst (.imm 0, ()))

private theorem wl_ext_clearBkt_wp (Γ : Env)
    {occ_bkt bkt_off tail_off : Nat} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {m0 : Mem 64} {occ32 : Val i32} {bkt64 tail64 : Val i64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kAfter : Expr Val Cont [i64]}
    (ho_pos : 0 < occ_bkt) (ho_bnd : occ_bkt < 2 ^ 31)
    (hb_cap : bkt_off + occ_bkt ≤ h0.scratch_cap.toNat)
    (ht_cap : tail_off + occ_bkt ≤ h0.scratch_cap.toNat)
    (hbt_disj : tail_off + occ_bkt ≤ bkt_off)
    (hsc_lt : h0.scratch_cap.toNat < 2 ^ 28)
    (hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hocc_eq : occ32 = BitVec.ofNat 32 occ_bkt)
    (hbkt_eq : bkt64 = BitVec.ofNat 64 bkt_off)
    (htail_eq : tail64 = BitVec.ofNat 64 tail_off)
    (hm_in : EvHeap h0 hp vs0 R m0)
    (hk : ∀ (vsa : ArrVals) (ma : Mem 64),
      (∀ a ≠ .scratch_buf, vsa a = vs0 a) →
      vsa.scratch_buf.length = h0.scratch_cap.toNat →
      (∀ k < occ_bkt,
        vsa.scratch_buf[bkt_off + k]? = some 0xFFFFFFFF#32 ∧
        vsa.scratch_buf[tail_off + k]? = some 0xFFFFFFFF#32) →
      (∀ idx, (idx < bkt_off ∨ bkt_off + occ_bkt ≤ idx) →
        (idx < tail_off ∨ tail_off + occ_bkt ≤ idx) →
        vsa.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      EvHeap h0 hp vsa R ma → wp Γ Q X kAfter ma) :
    wp Γ Q X (wl_ext_clearBktExpr h0.scratch_buf occ32 bkt64 tail64 kAfter) m0 := by
  subst hocc_eq hbkt_eq htail_eq
  unfold wl_ext_clearBktExpr
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (ia, ()) ma => ∃ vsa,
      ia.toNat ≤ occ_bkt ∧
      (∀ a ≠ .scratch_buf, vsa a = vs0 a) ∧
      vsa.scratch_buf.length = h0.scratch_cap.toNat ∧
      (∀ k < ia.toNat,
        vsa.scratch_buf[bkt_off + k]? = some 0xFFFFFFFF#32 ∧
        vsa.scratch_buf[tail_off + k]? = some 0xFFFFFFFF#32) ∧
      (∀ idx, (idx < bkt_off ∨ bkt_off + occ_bkt ≤ idx) →
        (idx < tail_off ∨ tail_off + occ_bkt ≤ idx) →
        vsa.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
      EvHeap h0 hp vsa R ma)
    (μ := fun (ia, ()) _ => occ_bkt - ia.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs0, Nat.zero_le _, fun _ _ => rfl, hscrl0,
            fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hm_in⟩)
    (fun _ ⟨ia, ⟨⟩⟩ ma ⟨vsa, hia_le, hvsa_eq, hscrl_a, hbk_a, hagree_a, hma⟩ _ => by
      have hm_scra := wl_carve_scr hma
      clear hma
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hia_lt : ia.toNat < occ_bkt := by
              have h1 : ia.toNat < occ_bkt % 2 ^ 32 % 2 ^ 64 := hc
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            have hia1 : (ia + 1).toNat = ia.toNat + 1 := by bv_omega
            omega
        · ftactic =>
            have hia_lt : ia.toNat < occ_bkt := by
              have h1 : ia.toNat < occ_bkt % 2 ^ 32 % 2 ^ 64 := hc
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            have hia1 : (ia + 1).toNat = ia.toNat + 1 := by bv_omega
            have hbi_arr : bkt_off + ia.toNat < vsa.scratch_buf.length := by rw [hscrl_a]; omega
            have hti_arr : tail_off + ia.toNat <
                (vsa.scratch_buf.set (bkt_off + ia.toNat) 0xFFFFFFFF#32).length := by
              rw [List.length_set, hscrl_a]; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ pk1 pk1_h _ _ m_new pk2 pk2_h _ hm_new
                let scr_a' := (vsa.scratch_buf.set (bkt_off + ia.toNat)
                  0xFFFFFFFF#32).set (tail_off + ia.toNat) 0xFFFFFFFF#32
                let vs_a' := vsa.set .scratch_buf scr_a'
                have hm_a' : EvHeap h0 hp vs_a' R m_new := by
                  have hm_p : EvHeap (h0.set_res_sz h0.res_sz) hp vs_a' R m_new :=
                    wl_pack_set_scr (by
                      dsimp only [FullHdr.At, vs_a', scr_a']
                      rw [wl_set_res_sz_self h0]
                      rw [pk2_h, pk1_h,
                        show ia.toNat + bkt_off = bkt_off + ia.toNat from Nat.add_comm _ _,
                        show ia.toNat + tail_off = tail_off + ia.toNat from Nat.add_comm _ _,
                        show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl] at hm_new
                      framecalc using hm_new)
                  simpa [wl_set_res_sz_self h0] using hm_p
                have hsb_a' : vs_a'.scratch_buf = scr_a' :=
                  ArrVals.get_set_self vsa .scratch_buf scr_a'
                refine ⟨vs_a', by rw [hia1]; omega,
                  fun a ha => (ArrVals.get_set_ne vsa ha scr_a').trans (hvsa_eq a ha),
                  by rw [hsb_a']; simp [scr_a', hscrl_a],
                  fun k hk => ?_, fun idx hb_o ht_o => ?_, hm_a'⟩
                · rw [hsb_a']; dsimp only [scr_a']
                  by_cases hki : k = ia.toNat
                  · subst hki
                    rw [List.getElem?_set_ne (by omega),
                      List.getElem?_set_self (by rw [hscrl_a]; omega),
                      List.getElem?_set_self (by simp [hscrl_a]; omega)]
                    exact ⟨rfl, rfl⟩
                  · have hk_lt : k < ia.toNat := by rw [hia1] at hk; omega
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    exact hbk_a k hk_lt
                · rw [hsb_a']; dsimp only [scr_a']
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact hagree_a idx hb_o ht_o
        · ftactic =>
            have hia_eq : ia.toNat = occ_bkt := by
              have h1 : ¬ ia.toNat < occ_bkt % 2 ^ 32 % 2 ^ 64 := hc
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
            have hma_p := ev_pack_single_heap (a := .scratch_buf) (by decide)
              (by simpa only [arrAtom] using hm_scra)
            clear hm_scra
            exact hk vsa ma hvsa_eq hscrl_a (hia_eq ▸ hbk_a) hagree_a hma_p)

private def wl_ext_clearInqExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr inq64 iw : V i64) (kAfter : Tup V [i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p_1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_1.fst, (.var iw, ()))⟩ fun p =>
    .jnz (.var p.fst)
      (.let_ ⟨.add i64, (.var inq64, (.var p_1.fst, ()))⟩ fun p =>
       .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
       .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
       .store (t := i32) (.imm 0) (.var p.fst)
         (.let_ ⟨.add i64, (.var p_1.fst, (.imm 1, ()))⟩ fun p =>
           .jump Js.fst (.var p.fst, ())))
      (kAfter p_1)) .nil) (fun Js => .jump Js.fst (.imm 0, ()))

private theorem wl_ext_clearInq_wp (Γ : Env)
    {inq_off : Nat} {h0 : FullHdr} {vsa : ArrVals} {hp : BitVec 64} {ma : Mem 64}
    {inq64 iw : Val i64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]}
    (hin_cap : inq_off + iw.toNat ≤ h0.scratch_cap.toNat)
    (hsc_lt : h0.scratch_cap.toNat < 2 ^ 28)
    (hscrl_a : vsa.scratch_buf.length = h0.scratch_cap.toNat)
    (hinq_eq : inq64 = BitVec.ofNat 64 inq_off)
    (hm_in : EvHeap h0 hp vsa R ma)
    (hk : ∀ (vsb : ArrVals) (mb : Mem 64),
      (∀ a ≠ .scratch_buf, vsb a = vsa a) →
      vsb.scratch_buf.length = h0.scratch_cap.toNat →
      (∀ idx, (idx < inq_off ∨ inq_off + iw.toNat ≤ idx) →
        vsb.scratch_buf[idx]? = vsa.scratch_buf[idx]?) →
      EvHeap h0 hp vsb R mb → wp Γ Q X (kAfter (iw, ())) mb) :
    wp Γ Q X (wl_ext_clearInqExpr h0.scratch_buf inq64 iw kAfter) ma := by
  subst hinq_eq
  unfold wl_ext_clearInqExpr
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (ib, ()) mb => ∃ vsb,
      ib.toNat ≤ iw.toNat ∧
      (∀ a ≠ .scratch_buf, vsb a = vsa a) ∧
      vsb.scratch_buf.length = h0.scratch_cap.toNat ∧
      (∀ idx, (idx < inq_off ∨ inq_off + iw.toNat ≤ idx) →
        vsb.scratch_buf[idx]? = vsa.scratch_buf[idx]?) ∧
      EvHeap h0 hp vsb R mb)
    (μ := fun (ib, ()) _ => iw.toNat - ib.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vsa, Nat.zero_le _, fun _ _ => rfl, hscrl_a, fun _ _ => rfl, hm_in⟩)
    (fun _ ⟨ib, ⟨⟩⟩ mb ⟨vsb, hib_le, hvsb_eq, hscrl_b, hagree_b, hmb⟩ _ => by
      have hm_scrb := wl_carve_scr hmb
      clear hmb
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hib_lt : ib.toNat < iw.toNat := hc
            have hib1 : (ib + 1).toNat = ib.toNat + 1 := by bv_omega
            omega
        · ftactic =>
            have hib_lt : ib.toNat < iw.toNat := hc
            have hib1 : (ib + 1).toNat = ib.toNat + 1 := by bv_omega
            have hii_arr : inq_off + ib.toNat < vsb.scratch_buf.length := by rw [hscrl_b]; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m_new pk' hpk' _ hm_new
                let scr_b' := vsb.scratch_buf.set (inq_off + ib.toNat) 0#32
                let vs_b' := vsb.set .scratch_buf scr_b'
                have hm_b' : EvHeap h0 hp vs_b' R m_new := by
                  have hm_p : EvHeap (h0.set_res_sz h0.res_sz) hp vs_b' R m_new :=
                    wl_pack_set_scr (by
                      dsimp only [FullHdr.At, vs_b', scr_b']
                      rw [wl_set_res_sz_self h0]
                      rw [hpk', show ib.toNat + inq_off = inq_off + ib.toNat from Nat.add_comm _ _]
                        at hm_new
                      framecalc using hm_new)
                  simpa [wl_set_res_sz_self h0] using hm_p
                have hsb_b' : vs_b'.scratch_buf = scr_b' :=
                  ArrVals.get_set_self vsb .scratch_buf scr_b'
                refine ⟨vs_b', by rw [hib1]; omega,
                  fun a ha => (ArrVals.get_set_ne vsb ha scr_b').trans (hvsb_eq a ha),
                  by rw [hsb_b']; simp [scr_b', hscrl_b],
                  fun idx hi => by
                    rw [hsb_b']; dsimp only [scr_b']
                    rw [List.getElem?_set_ne (by omega)]
                    exact hagree_b idx hi,
                  hm_b'⟩
        · ftactic =>
            have hib_eq : ib = iw := BitVec.eq_of_toNat_eq (by omega)
            subst hib_eq
            have hmb_p := ev_pack_single_heap (a := .scratch_buf) (by decide)
              (by simpa only [arrAtom] using hm_scrb)
            clear hm_scrb
            exact hk vsb mb hvsb_eq hscrl_b hagree_b hmb_p)

/-! ## 3. Canonical Top-Level WP Theorem (`kissat_congruence_worklist_extract_wp`) -/

/-- Canonical V2 WP proof for `kissat_congruence_worklist_extract` (`congWorklistExtractSpec`). -/
public theorem kissat_congruence_worklist_extract_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec) :
    ∀ args m Q X, congWorklistExtractSpec args m Q X →
      Func.wp Γ kissat_congruence_worklist_extract_body args m Q X := by
  rintro ⟨hp, g_len, ctrl_off, tick_lim, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, occ_bkt, bkt_off, tail_off, inq_off, q_off, ht_off, ht_sz, R,
      hlen0, hd0, hclr0, hrepr0, hg_pos, hg_le, hseq0, hlay0, hht0, hm, hQ⟩
  have hsc := hd0.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hceqs := wl_ctrl_eqs hsc hscrl0 hlay0
  have hlay_c := hlay0
  rcases hlay_c with ⟨hc_pos, hc_cap, hco12, _, hg_max, hs0, hs1, hs2, _, hs6, hs7, hs9,
    ho_pos, ho_max, hopow, hht_pos, hcq, hqi, hit, htb, hbh, hht_cap, _, _, _⟩
  unfold congOccBktMax at ho_max
  have hcv_bnd : h0.cur_vars.toNat < 2 ^ 29 := by
    have := hd0.bounds.max_vars_lt; have := hd0.bounds.cur_vars_le; unfold dimacsBound at *; omega
  have hht_bnd0 : ht_sz < 2 ^ 30 := by omega
  have hg_ht_le : g_len.toNat ≤ ht_off := by omega
  have hht_cap0 : ht_off + ht_sz ≤ h0.scratch_cap.toNat := hht_cap
  have hco0_arr : ctrl_off.toNat < vs0.scratch_buf.length := by rw [hscrl0]; omega
  have hco1_arr : ctrl_off.toNat + 1 < vs0.scratch_buf.length := by rw [hscrl0]; omega
  have hco2_arr : ctrl_off.toNat + 2 < vs0.scratch_buf.length := by rw [hscrl0]; omega
  have hco6_arr : ctrl_off.toNat + 6 < vs0.scratch_buf.length := by rw [hscrl0]; omega
  have hco7_arr : ctrl_off.toNat + 7 < vs0.scratch_buf.length := by rw [hscrl0]; omega
  have hco9_arr : ctrl_off.toNat + 9 < vs0.scratch_buf.length := by rw [hscrl0]; omega
  have hst0 : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs0 :=
    ⟨hlen0, hd0, UnitHdrFrame.refl h0, rfl, hrepr0, rfl⟩
  unfold Func.wp kissat_congruence_worklist_extract_body; dsimp only
  refine wp_join_group (ts := [i64])
    (fun (tlim, ()) mt => mt = m ∧ tlim.toNat ≤ 2 ^ 63 - 1)
    (fun _ ⟨tlim, ⟨⟩⟩ mt ⟨hmt, htlim_le⟩ => by
      subst hmt
      have hm_scr := wl_carve_scr hm
      clear hm
      sym =>
        fsteps_nogrp
        ftactic =>
          have hld1_eq : vs0.scratch_buf[ctrl_off.toNat]'hco0_arr = BitVec.ofNat 32 occ_bkt := by
            rw [← @Option.getD_some _ (vs0.scratch_buf[ctrl_off.toNat]'hco0_arr) 0#32,
              ← List.getElem?_eq_getElem hco0_arr]
            exact hceqs.2.2.2.2.2.2.2.1
          have hld2_eq : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 1]'hco1_arr) =
              BitVec.ofNat 64 bkt_off := by
            rw [← @Option.getD_some _ (vs0.scratch_buf[ctrl_off.toNat + 1]'hco1_arr) 0#32,
              ← List.getElem?_eq_getElem hco1_arr]
            exact hceqs.2.2.2.2.2.2.2.2.1
          have hld3_eq : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 2]'hco2_arr) =
              BitVec.ofNat 64 inq_off := by
            rw [← @Option.getD_some _ (vs0.scratch_buf[ctrl_off.toNat + 2]'hco2_arr) 0#32,
              ← List.getElem?_eq_getElem hco2_arr]
            exact hceqs.2.2.2.2.2.2.2.2.2.1
          have hld4_eq : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 6]'hco6_arr) =
              BitVec.ofNat 64 ht_off := by
            rw [← @Option.getD_some _ (vs0.scratch_buf[ctrl_off.toNat + 6]'hco6_arr) 0#32,
              ← List.getElem?_eq_getElem hco6_arr]
            exact hceqs.2.2.2.2.2.2.2.2.2.2.2.1
          have hld5_eq : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 7]'hco7_arr) =
              BitVec.ofNat 64 ht_sz := by
            rw [← @Option.getD_some _ (vs0.scratch_buf[ctrl_off.toNat + 7]'hco7_arr) 0#32,
              ← List.getElem?_eq_getElem hco7_arr]
            exact hceqs.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hld6_eq : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 9]'hco9_arr) =
              BitVec.ofNat 64 tail_off := by
            rw [← @Option.getD_some _ (vs0.scratch_buf[ctrl_off.toNat + 9]'hco9_arr) 0#32,
              ← List.getElem?_eq_getElem hco9_arr]
            exact hceqs.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hm_p0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
            (by simpa only [arrAtom] using hm_scr)
          clear hm_scr
          refine wl_ext_clearBkt_wp Γ ho_pos (by omega) (by omega) (by omega) htb hsc hscrl0
            hld1_eq hld2_eq hld6_eq hm_p0
            (fun vsa ma hvsa_eq hscrl_a hbk_a hagree_a hma => ?_)
          have hm_scra := wl_carve_scr hma
          clear hma hm_p0
          sym =>
            fsteps_nogrp
            ftactic =>
              have hma' := ev_pack_single_heap (a := .scratch_buf) (by decide)
                (by simpa only [arrAtom] using hm_scra)
              clear hm_scra
              refine wp_join_group (ts := [i64])
                (fun (iw, ()) m_iw => m_iw = ma ∧ iw.toNat = congInqWords h0.cur_vars.toNat)
                (fun _ ⟨iw, ⟨⟩⟩ m_iw ⟨hm_iw, hiw_eq⟩ => ?_)
                (fun _ _ => by
                  have hsh5 : ((h0.cur_vars + 31#64) >>> 5#64).toNat =
                      (h0.cur_vars.toNat + 31) / 32 := by
                    change ((h0.cur_vars + 31#64) >>> (5#64 : BitVec 64).toNat).toNat = _
                    rw [BitVec.toNat_ushiftRight, show (5#64 : BitVec 64).toNat = 5 from rfl,
                      Nat.shiftRight_eq_div_pow, show 2 ^ 5 = 32 from rfl]
                    congr 1; bv_omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h0c : ((h0.cur_vars + 31#64) >>> 5#64).toNat = 0 := by
                          simpa using congrArg BitVec.toNat hc
                        rw [hsh5] at h0c
                        have : h0.cur_vars.toNat = 0 := by omega
                        simp [congInqWords, this]
                    · ftactic =>
                        have hne0 : ((h0.cur_vars + 31#64) >>> 5#64).toNat ≠ 0 :=
                          fun h => hc (by simpa using BitVec.eq_of_toNat_eq h)
                        rw [hsh5] at hne0
                        change ma = ma ∧
                          ((h0.cur_vars + 31#64) >>> 5#64).toNat = congInqWords h0.cur_vars.toNat
                        rw [hsh5]; unfold congInqWords; exact ⟨rfl, by omega⟩)
              subst hm_iw
              rw [Blocks.get_here]
              refine wl_ext_clearInq_wp Γ (by rw [hiw_eq]; omega) hsc hscrl_a hld3_eq hma'
                (fun vsb mb hvsb_eq hscrl_b hagree_b hmb => ?_)
              have hagree_b' : ∀ idx,
                  (idx < inq_off ∨ inq_off + congInqWords h0.cur_vars.toNat ≤ idx) →
                  vsb.scratch_buf[idx]? = vsa.scratch_buf[idx]? := by
                simpa only [← hiw_eq] using hagree_b
              have hm_scrb := wl_carve_scr hmb
              clear hmb
              have hco4_arr : ctrl_off.toNat + 4 < vsb.scratch_buf.length := by
                rw [hscrl_b]; omega
              have hco5_arr : ctrl_off.toNat + 5 <
                  (vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).length := by
                rw [List.length_set, hscrl_b]; omega
              have hco10_arr : ctrl_off.toNat + 10 <
                  ((vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set
                    (ctrl_off.toNat + 5) 0#32).length := by
                rw [List.length_set, List.length_set, hscrl_b]; omega
              have hco11_arr : ctrl_off.toNat + 11 <
                  (((vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set
                    (ctrl_off.toNat + 5) 0#32).set
                    (ctrl_off.toNat + 10) 0xFFFFFFFF#32).length := by
                rw [List.length_set, List.length_set, List.length_set, hscrl_b]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ _ _ pk3 pk3_h _ _ m_init
                    pk4 pk4_h _ hm_init
                  let scr_i := (((vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set
                    (ctrl_off.toNat + 5) 0#32).set (ctrl_off.toNat + 10) 0xFFFFFFFF#32).set
                    (ctrl_off.toNat + 11) 0#32
                  let vs_i := vsb.set .scratch_buf scr_i
                  have hm_i : EvHeap h0 hp vs_i R m_init := by
                    have hm_p : EvHeap (h0.set_res_sz h0.res_sz) hp vs_i R m_init :=
                      wl_pack_set_scr (by
                        dsimp only [FullHdr.At, vs_i, scr_i]
                        rw [wl_set_res_sz_self h0]
                        rw [pk4_h, pk3_h, pk2_h, pk1_h,
                          show (4294967295#32 : BitVec 32) = 0xFFFFFFFF#32 from rfl] at hm_init
                        framecalc using hm_init)
                    simpa [wl_set_res_sz_self h0] using hm_p
                  have hsb_i : vs_i.scratch_buf = scr_i :=
                    ArrVals.get_set_self vsb .scratch_buf scr_i
                  have hscrl_i : vs_i.scratch_buf.length = h0.scratch_cap.toNat := by
                    rw [hsb_i]; simp [scr_i, hscrl_b]
                  have hother_i : ∀ a ≠ .scratch_buf, vs_i a = vs0 a := fun a ha =>
                    (ArrVals.get_set_ne vsb ha scr_i).trans ((hvsb_eq a ha).trans (hvsa_eq a ha))
                  have hlen_i : ArrLensOk h0 congEvalGateArrs vs_i := fun a hmem => by
                    by_cases hsa : a = .scratch_buf
                    · subst hsa; exact hscrl_i
                    · rw [hother_i a hsa]; exact hlen0 a hmem
                  have hcore_i := cg_congDenseCore_congr hd0 rfl rfl rfl rfl rfl
                    hd0.cur_level_zero rfl rfl hd0.witness.inconsistent_sound
                    (hother_i .values (by decide)) (hother_i .level (by decide))
                    (hother_i .reason (by decide)) (hother_i .trail (by decide))
                    (hother_i .trail_pos (by decide)) (hother_i .frame_trail (by decide))
                    (hother_i .arena (by decide)) (hother_i .watch_vec (by decide))
                    (hother_i .watch_stk (by decide))
                  have hclr_i : CongLitMarksClear h0.max_vars.toNat vs_i.lit_mark := by
                    have heq : vs_i.lit_mark = vs0.lit_mark := hother_i .lit_mark (by decide)
                    rw [heq]; exact hclr0
                  have hrefs_i : arenaClauseRefs vs_i.arena h0.arena_len.toNat =
                      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                    have heq : vs_i.arena = vs0.arena := hother_i .arena (by decide)
                    rw [heq]
                  have hrepr_i : CongReprInv F_cur (2 * h0.cur_vars.toNat) vs_i.repr := by
                    have heq : vs_i.repr = vs0.repr := hother_i .repr (by decide)
                    rw [heq]; exact hrepr0
                  have hst_i : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs_i :=
                    ⟨hlen_i, hcore_i, UnitHdrFrame.refl h0, hrefs_i, hrepr_i,
                      by rw [show vs_i.glue_used = vs0.glue_used from
                           hother_i .glue_used (by decide)]⟩
                  have hno_ctl_i : ∀ idx, idx ≠ ctrl_off.toNat + 4 → idx ≠ ctrl_off.toNat + 5 →
                      idx ≠ ctrl_off.toNat + 10 → idx ≠ ctrl_off.toNat + 11 →
                      scr_i[idx]? = vsb.scratch_buf[idx]? := fun idx h4 h5 h10 h11 => by
                    dsimp only [scr_i]
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  have hdisj_i : ∀ idx,
                      (idx < inq_off ∨ inq_off + congInqWords h0.cur_vars.toNat ≤ idx) →
                      (idx < bkt_off ∨ bkt_off + occ_bkt ≤ idx) →
                      (idx < tail_off ∨ tail_off + occ_bkt ≤ idx) →
                      idx ≠ ctrl_off.toNat + 4 → idx ≠ ctrl_off.toNat + 5 →
                      idx ≠ ctrl_off.toNat + 10 → idx ≠ ctrl_off.toNat + 11 →
                      vs_i.scratch_buf[idx]? = vs0.scratch_buf[idx]? :=
                    fun idx h1 h2 h3 h4 h5 h10 h11 => by
                      rw [hsb_i, hno_ctl_i idx h4 h5 h10 h11, hagree_b' idx h1, hagree_a idx h2 h3]
                  have hlay_i : CongCtrlLayout h0 vs_i.scratch_buf g_len.toNat ctrl_off.toNat
                      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
                    refine ⟨hc_pos, hc_cap, hco12, hg_le, hg_max,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]; exact hs0,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]; exact hs1,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]; exact hs2,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]
                         exact hlay0.2.2.2.2.2.2.2.2.1,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]; exact hs6,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]; exact hs7,
                      by rw [hdisj_i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                           (by omega) (by omega) (by omega) (by omega)]; exact hs9,
                      ho_pos, ho_max, hopow, hht_pos, hcq, hqi, hit, htb, hbh, hht_cap,
                      ?_, ?_, ?_⟩
                    · rw [hsb_i]; dsimp only [scr_i]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        List.getElem?_set_ne (by omega),
                        List.getElem?_set_self (by rw [hscrl_b]; omega)]
                      simpa using ho_pos
                    · rw [hsb_i]; dsimp only [scr_i]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        List.getElem?_set_self (by simp [hscrl_b]; omega)]
                      simp
                    · rw [hsb_i]; dsimp only [scr_i]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        List.getElem?_set_self (by simp [hscrl_b]; omega)]
                      intro k hk; simp at hk
                  have hpre_i : ∀ idx < g_len.toNat,
                      vs_i.scratch_buf[idx]? = vs0.scratch_buf[idx]? := fun idx hi =>
                    hdisj_i idx (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
                      (by omega) (by omega) (by omega) (by omega)
                  have hseq_i := congGateSeqOk_frame_slice (fun idx _ hi => hpre_i idx hi) hseq0
                  have hht_i : CongHtInv congAndArityMax F_cur h0.cur_vars.toNat vs_i.scratch_buf
                      vs_i.scratch_buf g_len.toNat ht_off ht_sz := fun k hk => by
                    rw [hdisj_i (ht_off + k) (Or.inr (by omega)) (Or.inr (by omega))
                      (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)]
                    rcases hht0 k hk with h1 | h2 | ⟨hg, hin⟩
                    · exact Or.inl h1
                    · exact Or.inr (Or.inl h2)
                    · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_i hg,
                        congGateInSeq_frame hpre_i hin⟩)
                  have hocc_i : CongOccListsOk g_len.toNat g_len.toNat ctrl_off.toNat occ_bkt
                      bkt_off tail_off vs_i.scratch_buf := by
                    refine congOccListsOk_empty hg_le ?_ ?_
                    · intro b hb
                      rw [hsb_i, hno_ctl_i _ (by omega) (by omega) (by omega) (by omega),
                        hagree_b' _ (Or.inr (by omega)), (hbk_a b hb).1]
                      rfl
                    · intro b hb
                      rw [hsb_i, hno_ctl_i _ (by omega) (by omega) (by omega) (by omega),
                        hagree_b' _ (Or.inr (by omega)), (hbk_a b hb).2]
                      rfl
                  have hc10_i : vs_i.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 := by
                    rw [hsb_i]; dsimp only [scr_i]
                    rw [List.getElem?_set_ne (by omega),
                      List.getElem?_set_self (by simp [hscrl_b]; omega)]
                  have hc11_i : vs_i.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 := by
                    rw [hsb_i]; dsimp only [scr_i]
                    rw [List.getElem?_set_self (by simp [hscrl_b]; omega)]
                  have hin_i : CongGateInSeq vs_i.scratch_buf g_len.toNat 0 0 :=
                    congGateInSeq_frame hpre_i (.here hg_pos)
                  have hok_i : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
                      inq_off q_off ht_off ht_sz g_len.toNat h0 h0 vs0 vs_i :=
                    ⟨hst_i, hclr_i, hlay_i, hseq_i, hht_i, hocc_i⟩
                  rw [hld1_eq, hld2_eq, hld4_eq, hld5_eq, hld6_eq]
                  change wp Γ Q X (wl_ext_mainLoopExpr hp g_len ctrl_off tlim h0.scratch_buf
                    (BitVec.ofNat 32 occ_bkt) (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 ht_off)
                    (BitVec.ofNat 64 tail_off) (BitVec.ofNat 64 ht_sz) iw) m_init
                  exact wl_ext_mainLoop_wp Γ hEval hg_pos hg_le hc_cap htlim_le hht_pos hht_bnd0
                    hg_ht_le hht_cap0 hceqs.2.1 hceqs.2.2.1 hceqs.2.2.2.1 hceqs.2.2.2.2.1 ho_pos
                    hopow hin_i hc10_i hc11_i hok_i hm_i hQ)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => refine ⟨rfl, by simp⟩
        · ftactic =>
            have hle63 : tick_lim.toNat ≤ 2 ^ 63 - 1 := by
              have hnot : ¬ (9223372036854775807#64 < tick_lim) := hc
              bv_omega
            exact ⟨rfl, hle63⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
