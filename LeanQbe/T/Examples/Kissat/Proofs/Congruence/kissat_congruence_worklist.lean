/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistInit
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Worklist WP Proof (`Proofs.Congruence.kissat_congruence_worklist`)

Canonical `Func.wp` proof for `kissat_congruence_worklist` against `congWorklistSpec`.
Factored into modular private helpers (`wl_grow_rehash_wp`, `wl_nd_loop_wp`, `wl_inv2_wp`).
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
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

private theorem wl_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

private theorem wl_pack_scr_same {h0 h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h0.scratch_buf scr' ⋆
      (ArrSet h (List.filter (fun x => decide (¬x = ArrayFieldTag.scratch_buf))
        congEvalGateArrs) vs ⋆ R))) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  have hm_p : EvHeap (h.set_res_sz h.res_sz) hp (vs.set .scratch_buf scr') R m :=
    wl_pack_set_scr (by
      dsimp only [FullHdr.At]
      rw [wl_set_res_sz_self h, wl_scr_congr hcfg]
      framecalc using hm)
  simpa [wl_set_res_sz_self h] using hm_p

private theorem wl_core_with_scr_same {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)}
    (hst : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs)
    (hclr : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hlen' : scr'.length = h.scratch_cap.toNat) :
    CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 (vs.set .scratch_buf scr') ∧
    CongLitMarksClear h.max_vars.toNat (vs.set .scratch_buf scr').lit_mark := by
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a :=
    fun a hne => ArrVals.get_set_ne vs hne scr'
  have hsb : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  have hl' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hsa : a = .scratch_buf
    · subst hsa; change vs'.scratch_buf.length = h.scratch_cap.toNat; rw [hsb]; exact hlen'
    · rw [hun a hsa]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  refine ⟨⟨hl', hcore', hst.hdr, ?_, ?_⟩, ?_⟩
  · rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  · rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  · rw [show vs'.lit_mark = vs.lit_mark from hun .lit_mark (by decide)]; exact hclr

private theorem wl_pop_scr_rw {scr : List (BitVec 32)} {c4 c5 qo io bo ob : Nat}
    (hc4' : c4 < scr.length) (hc5' : c5 < scr.length)
    (hqa' : qo + (scr[c4]'hc4').toNat < scr.length) :
    (((scr.set c4 ((scr[c4]'hc4' + 1#32) &&& BitVec.ofNat 32 ob - 1#32)).set c5
      (scr[c5]'hc5' - 1#32)).set (io + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat) 0#32).set
      (bo + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat) 0xFFFFFFFF#32 =
    (((scr.set c4 ((scr[c4]?.getD 0#32 + 1#32) &&& BitVec.ofNat 32 ob - 1#32)).set c5
      (scr[c5]?.getD 0#32 - 1#32)).set
      (io + (scr[qo + (scr[c4]?.getD 0#32).toNat]?.getD 0#32).toNat) 0#32).set
      (bo + (scr[qo + (scr[c4]?.getD 0#32).toNat]?.getD 0#32).toNat) 0xFFFFFFFF#32 := by
  have h1 : scr[c4]?.getD 0#32 = scr[c4]'hc4' := by
    rw [List.getElem?_eq_getElem hc4', Option.getD_some]
  have h2 : scr[c5]?.getD 0#32 = scr[c5]'hc5' := by
    rw [List.getElem?_eq_getElem hc5', Option.getD_some]
  have h3 : scr[qo + (scr[c4]'hc4').toNat]?.getD 0#32 =
      scr[qo + (scr[c4]'hc4').toNat]'hqa' := by
    rw [List.getElem?_eq_getElem hqa', Option.getD_some]
  rw [h1, h2, h3]

private theorem wl_pop_nd_rw {scr : List (BitVec 32)} {c4 c5 qo io bo ob : Nat}
    (hc4' : c4 < scr.length) (hc5' : c5 < scr.length)
    (hqa' : qo + (scr[c4]'hc4').toNat < scr.length)
    (hb_lt : (scr[qo + (scr[c4]?.getD 0#32).toNat]?.getD 0#32).toNat < ob)
    (hc5_lo : c4 + 1 = c5) (hci : c5 < io) (hib : io + ob ≤ bo)
    (h3 : bo + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat <
      (((scr.set c4 ((scr[c4]'hc4' + 1#32) &&& BitVec.ofNat 32 ob - 1#32)).set c5
        (scr[c5]'hc5' - 1#32)).set (io + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat)
        0#32).length) :
    (((scr.set c4 ((scr[c4]'hc4' + 1#32) &&& BitVec.ofNat 32 ob - 1#32)).set c5
      (scr[c5]'hc5' - 1#32)).set (io + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat) 0#32)[
        bo + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat]'h3 =
    scr[bo + (scr[qo + (scr[c4]?.getD 0#32).toNat]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 := by
  have h1 : scr[c4]?.getD 0#32 = scr[c4]'hc4' := by
    rw [List.getElem?_eq_getElem hc4', Option.getD_some]
  have hb_eq : scr[qo + (scr[c4]?.getD 0#32).toNat]?.getD 0#32 =
      scr[qo + (scr[c4]'hc4').toNat]'hqa' := by
    rw [h1, List.getElem?_eq_getElem hqa', Option.getD_some]
  have hlen3 : (((scr.set c4 ((scr[c4]'hc4' + 1#32) &&& BitVec.ofNat 32 ob - 1#32)).set c5
      (scr[c5]'hc5' - 1#32)).set (io + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat) 0#32).length =
      scr.length := by simp
  have hb_arr : bo + (scr[qo + (scr[c4]'hc4').toNat]'hqa').toNat < scr.length :=
    hlen3 ▸ h3
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega), hb_eq, List.getElem?_eq_getElem hb_arr, Option.getD_some]

/-! ## 1. Grow / Flush Rehash Decision (`wl_growRehashExpr` / `wl_grow_rehash_wp`) -/

private def wl_growRehashExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr tlim htOff htSz gLen ctrlOff rehashes ticksCur io go : V i64)
    (ep : V i32) (J_outer : L [i64, i64, i64, i64, i64, i32]) : Expr V L [i64] :=
  .group (sig := [[.bool]]) (fun _Js_4 => .cons (fun p_79 =>
    .group (sig := [[.bool]]) (fun _Js_5 => .cons (fun p_80 =>
      .group (sig := [[i64, i64, i64, i64, i64]]) (fun _Js_6 => .cons (fun p =>
        .let_ ⟨.add i32, (.var ep, (.imm 1, ()))⟩ fun p_81 =>
        .jump J_outer (.var p.fst, (.var p.snd.fst, (.var p.snd.snd.fst,
          (.var p.snd.snd.snd.fst, (.var p.snd.snd.snd.snd.fst, (.var p_81.fst, ()))))))
      ) .nil) fun Js =>
      .group (sig := [[]]) (fun _Js_6 => .cons (fun _p_81 =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var ticksCur, (.var tlim, ()))⟩ fun p_82 =>
        .jnz (.var p_82.fst)
          (wl_rehashExpr hp scrPtr tlim htOff htSz gLen ctrlOff rehashes ticksCur ep
            p_79.fst Js.fst)
          (.jump Js.fst (.var htSz, (.var io, (.var ticksCur,
            (.var rehashes, (.var go, ()))))))
      ) .nil) fun Js_6 =>
      .jnz (.var p_79.fst) (.jump Js_6.fst ()) (
      .jnz (.var p_80.fst) (.jump Js_6.fst ()) (
      .jump Js.fst (.var htSz, (.var io, (.var ticksCur,
        (.var rehashes, (.var go, ())))))))
    ) .nil) fun Js =>
    .jnz (.var p_79.fst) (.jump Js.fst (.imm false, ())) (
      .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p =>
      .load i64 (.var p.fst) fun ld =>
      .let_ ⟨.mul i64, (.var ld, (.imm 4, ()))⟩ fun p =>
      .let_ ⟨.mul i64, (.var htSz, (.imm 3, ()))⟩ fun p_80 =>
      .let_ ⟨.cmp .uge i64 .bool rfl, (.var p.fst, (.var p_80.fst, ()))⟩ fun p =>
      .jnz (.var p.fst) (
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var rehashes, (.imm 4, ()))⟩ fun p =>
        .jnz (.var p.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ()))
      ) (.jump Js.fst (.imm false, ()))
    )
  ) .nil) fun Js =>
  .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p_79 =>
  .load i64 (.var p_79.fst) fun ld =>
  .let_ ⟨.mul i64, (.var ld, (.imm 2, ()))⟩ fun p_80 =>
  .let_ ⟨.cmp .uge i64 .bool rfl, (.var p_80.fst, (.var htSz, ()))⟩ fun p_81 =>
  .jnz (.var p_81.fst) (
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var htSz, (.imm 8388608, ()))⟩ fun p_82 =>
    .jnz (.var p_82.fst) (
      .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_83 =>
      .let_ ⟨.shl i64, (.var htSz, (.var p_83.fst, ()))⟩ fun p_84 =>
      .let_ ⟨.add i64, (.var htOff, (.var p_84.fst, ()))⟩ fun p_85 =>
      .let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun p =>
      .load i64 (.var p.fst) fun ld =>
      .let_ ⟨.cmp .ule i64 .bool rfl, (.var p_85.fst, (.var ld, ()))⟩ fun p =>
      .jnz (.var p.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ()))
    ) (.jump Js.fst (.imm false, ()))
  ) (.jump Js.fst (.imm false, ()))

private theorem wl_grow_rehash_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ht_sz_o g_len ctrl_off tlim ticks_o rehashes_o ticks_a io go : BitVec 64}
    {ql ep : BitVec 32} {ma : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {J_outer : Cont [i64, i64, i64, i64, i64, i32]}
    (hg_pos : 0 < g_len.toNat) (hht_pos : 0 < ht_sz_o.toNat)
    (hht_bnd : ht_sz_o.toNat < 2 ^ 30) (hht_max : ht_sz_o.toNat ≤ 2 * congHashMaxSz)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap : ht_off + ht_sz_o.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (hta_lo : ticks_o.toNat ≤ ticks_a.toNat) (hta_le : ticks_a.toNat ≤ tlim.toNat + 2)
    (hta_eq : ticks_o.toNat = ticks_a.toNat → ha.inconsistent = 0#64 ∧
      (vsa.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)
    (hreh_le : rehashes_o.toNat ≤ 4)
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
    (hJ_outer : ∀ ht_sz_b ib ticks_b reh_b gb ep_b mb,
      (∃ hb vsb,
        0 < ht_sz_b.toNat ∧ ht_sz_b.toNat ≤ 2 * congHashMaxSz ∧ ht_sz_b.toNat < 2 ^ 30 ∧
        ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ reh_b.toNat ≤ 4 ∧
        ticks_o.toNat ≤ ticks_b.toNat ∧ ticks_b.toNat ≤ tlim.toNat + 2 ∧
        (ticks_o.toNat < ticks_b.toNat ∨ (hb.inconsistent = 0#64 ∧
          (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)) ∧
        WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
          q_off ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb) →
      J_outer (ht_sz_b, ib, ticks_b, reh_b, gb, ep_b, ()) mb) :
    wp Γ Q X (wl_growRehashExpr hp h0.scratch_buf tlim (BitVec.ofNat 64 ht_off)
      ht_sz_o g_len ctrl_off rehashes_o ticks_a io go ep J_outer) ma := by
  have hsc := hoka.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscp_a := wl_scap_congr hoka.1.hdr.cfg
  unfold wl_growRehashExpr
  refine wp_join_group
    (fun (dg, ()) mdg => mdg = ma ∧ (dg = true →
      ht_sz_o.toNat < 8388608 ∧ ht_off + (ht_sz_o <<< 1#64).toNat ≤ h0.scratch_cap.toNat))
    (fun _ ⟨dg, ⟨⟩⟩ mdg ⟨hmdg, hdg⟩ => by
      have hma_g := hmdg.symm ▸ hma
      refine wp_join_group
        (fun (df, ()) mdf => mdf = mdg ∧ (df = true → dg = false ∧ rehashes_o.toNat < 4))
        (fun _ ⟨df, ⟨⟩⟩ mdf ⟨hmdf, hdf⟩ => by
          have hma_f := hmdf.symm ▸ hma_g
          refine wp_join_group
            (fun (ht_sz_b, _ib, ticks_b, reh_b, _gb, ()) mb => ∃ hb vsb,
              0 < ht_sz_b.toNat ∧ ht_sz_b.toNat ≤ 2 * congHashMaxSz ∧ ht_sz_b.toNat < 2 ^ 30 ∧
              ht_off + ht_sz_b.toNat ≤ h0.scratch_cap.toNat ∧ reh_b.toNat ≤ 4 ∧
              ticks_o.toNat ≤ ticks_b.toNat ∧ ticks_b.toNat ≤ tlim.toNat + 2 ∧
              (ticks_o.toNat < ticks_b.toNat ∨ (hb.inconsistent = 0#64 ∧
                (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)) ∧
              WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
                q_off ht_off ht_sz_b.toNat occ_end h0 hb vs0 vsb ∧ EvHeap hb hp vsb R mb)
            (fun _ ⟨_, _, _, _, _, ⟨⟩⟩ _ hinv => by
              sym =>
                fsteps_nogrp
                ftactic => exact hinv)
            (fun Jreh hJreh => by
              have hstep_a : ticks_o.toNat < ticks_a.toNat ∨ (ha.inconsistent = 0#64 ∧
                  (vsa.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat) := by
                rcases Nat.lt_or_eq_of_le hta_lo with hlt | heq
                · exact Or.inl hlt
                · exact Or.inr (hta_eq heq)
              refine wp_join_group (fun () md => md = mdf ∧ (dg = true ∨ df = true))
                (fun _ ⟨⟩ md ⟨hmd, hor⟩ => by
                  subst hmd
                  have hdf_b : dg = false → rehashes_o.toNat < 4 := fun hdgf =>
                    (hdf (hor.resolve_left (by simp [hdgf]))).2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact wl_rehash_wp Γ hEval hg_pos hht_pos hht_bnd hht_max hg_ht_le hht_cap
                          hc_cap htlim_le hc hta_lo hta_eq hdg hdf_b hreh_le hoka hma_f hQ
                          fun ys mb ⟨hb, vsb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
                            rcases ys with ⟨a, b, c, d, e, ⟨⟩⟩
                            exact hJreh (a, b, c, d, e, ()) mb
                              ⟨hb, vsb, h1, h2, h3, h4, h5, h6, by omega, h8, h9, h10⟩
                    · ftactic =>
                        exact ⟨ha, vsa, hht_pos, hht_max, hht_bnd, hht_cap, hreh_le, hta_lo,
                          hta_le, hstep_a, hoka, hma_f⟩)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, Or.inl hc⟩
                    · ftactic => exact ⟨rfl, Or.inr hc⟩
                    · ftactic =>
                        exact ⟨ha, vsa, hht_pos, hht_max, hht_bnd, hht_cap, hreh_le, hta_lo,
                          hta_le, hstep_a, hoka, hma_f⟩)))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, fun h => by cases h⟩
            · ftactic => exact ⟨rfl, fun _ => ⟨by assumption, hc⟩⟩
            · ftactic => exact ⟨rfl, fun h => by cases h⟩
            · ftactic => exact ⟨rfl, fun h => by cases h⟩))
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt_m : ht_sz_o.toNat < 8388608 := by assumption
            have hsh : (ht_sz_o <<< 1#64).toNat = 2 * ht_sz_o.toNat := wl_bv64_shl1_lt (by omega)
            have hcap_a : ht_off + 2 * ht_sz_o.toNat ≤ ha.scratch_cap.toNat := hc
            exact ⟨rfl, fun _ => ⟨hlt_m, by rw [hsh, ← hscp_a]; exact hcap_a⟩⟩
        · ftactic => exact ⟨rfl, fun h => by cases h⟩
        · ftactic => exact ⟨rfl, fun h => by cases h⟩
        · ftactic => exact ⟨rfl, fun h => by cases h⟩)

/-! ## 2. Occurrence List Loop (`wl_ndLoopExpr` / `wl_nd_loop_wp`) -/

private def wl_ndLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr reprPtr tlim htOff htSz _gLen ctrlOff bktOff : V i64)
    (occU ep : V i32) (ticksInit : V i64) (ndInit : V i32)
    (after : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i32]]) (fun Js_2 => .cons (fun p_77 =>
    .group (sig := [[]]) (fun _Js_3 => .cons (fun _p_78 => after p_77.fst) .nil) fun Js_3 =>
    .let_ ⟨.cmp .ne i32 .bool rfl, (.var p_77.snd.fst, (.imm 4294967295, ()))⟩ fun p_78 =>
    .jnz (.var p_78.fst) (
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p_79 =>
      .load i64 (.var p_79.fst) fun ld_14 =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld_14, (.imm 0, ()))⟩ fun p_80 =>
      .jnz (.var p_80.fst) (
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_77.fst, (.var tlim, ()))⟩ fun p_81 =>
        .jnz (.var p_81.fst) (
          .let_ ⟨.zext 32 64, (.var p_77.snd.fst, ())⟩ fun p_82 =>
          .let_ ⟨.mul i64, (.var p_82.fst, (.imm 4, ()))⟩ fun p_83 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_83.fst, ()))⟩ fun p_84 =>
          .load i32 (.var p_84.fst) fun ld_15 =>
          .let_ ⟨.zext 32 64, (.var ld_15, ())⟩ fun p_85 =>
          .let_ ⟨.zext 32 64, (.var p_77.snd.fst, ())⟩ fun p_86 =>
          .let_ ⟨.add i64, (.var p_86.fst, (.imm 1, ()))⟩ fun p_87 =>
          .let_ ⟨.mul i64, (.var p_87.fst, (.imm 4, ()))⟩ fun p_88 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_88.fst, ()))⟩ fun p_89 =>
          .load i32 (.var p_89.fst) fun ld_16 =>
          .let_ ⟨.zext 32 64, (.var p_77.snd.fst, ())⟩ fun p_90 =>
          .let_ ⟨.add i64, (.var p_90.fst, (.imm 2, ()))⟩ fun p_91 =>
          .let_ ⟨.mul i64, (.var p_91.fst, (.imm 4, ()))⟩ fun p_92 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_92.fst, ()))⟩ fun p_93 =>
          .load i32 (.var p_93.fst) fun ld_17 =>
          .let_ ⟨.add i64, (.var p_77.fst, (.imm 2, ()))⟩ fun p_94 =>
          .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
            "kissat_congruence_eval_gate"
            (.var hp, (.var p_85.fst, (.var htOff, (.var htSz, (.var ep, (.var ctrlOff, ()))))))
            fun p =>
          .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p_95 =>
          .let_ ⟨.cmp .ne i64 .bool rfl, (.var p_95.fst, (.imm 0, ()))⟩ fun p_96 =>
          .jnz (.var p_96.fst) (.ret (.imm 20, ())) (
            .group (sig := [[]]) (fun _Js => .cons (fun _ =>
              .jump Js_2.fst (.var p_94.fst, (.var ld_17, ()))) .nil) fun Js =>
            .let_ ⟨.and i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
            .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
            .jnz (.var p.fst)
              (wl_relinkExpr reprPtr scrPtr bktOff occU p_77.snd.fst ld_16 Js.fst)
              (.jump Js.fst ())
          )
        ) (.jump Js_3.fst ())
      ) (.jump Js_3.fst ())
    ) (.jump Js_3.fst ())
  ) .nil) fun Js => .jump Js.fst (.var ticksInit, (.var ndInit, ()))

private theorem wl_nd_loop_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off inq_off q_off ht_off occ_end : Nat}
    {h0 hp_h : FullHdr} {vs0 vs_p : ArrVals}
    {hp g_len ctrl_off tlim ht_sz_o ticks_o : BitVec 64}
    {ql ep nd_init : BitVec 32} {mp : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {after : Val i64 → Expr Val (fun ts => Cont ts) [i64]}
    (hht_pos : 0 < ht_sz_o.toNat) (hht_bnd : ht_sz_o.toNat < 2 ^ 30)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap : ht_off + ht_sz_o.toNat ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ occ_bkt = 2 ^ p)
    (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hto_lt : ticks_o.toNat < tlim.toNat) (hinc_p : hp_h.inconsistent = 0#64)
    (hnd_init : nd_init.toNat ≠ 4294967295 →
      g_len.toNat ≤ nd_init.toNat ∧ nd_init.toNat + 2 < occ_end ∧
      (nd_init.toNat - g_len.toNat) % 3 = 0)
    (hql_p : (vs_p.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat)
    (hok_p : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
      q_off ht_off ht_sz_o.toNat occ_end h0 hp_h vs0 vs_p)
    (hm_p : EvHeap hp_h hp vs_p R mp)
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
    (hafter : ∀ ticks_a : Val i64, ∀ ha vsa ma,
      ticks_o.toNat ≤ ticks_a.toNat → ticks_a.toNat ≤ tlim.toNat + 2 →
      (ticks_o.toNat = ticks_a.toNat → ha.inconsistent = 0#64 ∧
        (vsa.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat) →
      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
        q_off ht_off ht_sz_o.toNat occ_end h0 ha vs0 vsa →
      EvHeap ha hp vsa R ma →
      wp Γ Q X (after ticks_a) ma) :
    wp Γ Q X (wl_ndLoopExpr hp h0.scratch_buf h0.repr tlim (BitVec.ofNat 64 ht_off)
      ht_sz_o g_len ctrl_off (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 32 occ_bkt) ep
      ticks_o nd_init after) mp := by
  have hsc := hok_p.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  unfold wl_ndLoopExpr
  refine wp_loop_inv
    (Inv := fun (ticks_n, nd, ()) mn => ∃ hn vsn,
      ticks_o.toNat ≤ ticks_n.toNat ∧ ticks_n.toNat ≤ tlim.toNat + 2 ∧
      (nd.toNat ≠ 4294967295 →
        g_len.toNat ≤ nd.toNat ∧ nd.toNat + 2 < occ_end ∧
        (nd.toNat - g_len.toNat) % 3 = 0) ∧
      (ticks_o.toNat = ticks_n.toNat → hn.inconsistent = 0#64 ∧
        (vsn.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat) ∧
      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
        ht_off ht_sz_o.toNat occ_end h0 hn vs0 vsn ∧
      EvHeap hn hp vsn R mn)
    (μ := fun (ticks_n, _, ()) _ => tlim.toNat - ticks_n.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨hp_h, vs_p, Nat.le_refl _, by omega, hnd_init, fun _ => ⟨hinc_p, hql_p⟩,
            hok_p, hm_p⟩)
    (fun _ ⟨ticks_n, nd, ⟨⟩⟩ mn
        ⟨hn, vsn, htn_lo, htn_le, hnd_ok, htn_eq, hok_n, hmn⟩ ih_nd => by
      refine wp_join_group
        (fun () ma => ∃ ha vsa,
          ticks_o.toNat ≤ ticks_n.toNat ∧ ticks_n.toNat ≤ tlim.toNat + 2 ∧
          (ticks_o.toNat = ticks_n.toNat → ha.inconsistent = 0#64 ∧
            (vsa.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat) ∧
          WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
            ht_off ht_sz_o.toNat occ_end h0 ha vs0 vsa ∧
          EvHeap ha hp vsa R ma)
        (fun _ ⟨⟩ ma ⟨ha, vsa, _, _, hta_eq, hok_a, hma⟩ =>
          hafter ticks_n ha vsa ma htn_lo htn_le hta_eq hok_a hma)
        (fun _ _ => by
          have hst_n := hok_n.1
          have hlay_n := hok_n.2.2.1
          have hseq_n := hok_n.2.2.2.1
          have hht_n := hok_n.2.2.2.2.1
          have hocc_n := hok_n.2.2.2.2.2
          have hscrl_n : vsn.scratch_buf.length = hn.scratch_cap.toNat :=
            hst_n.arr_lens .scratch_buf (by decide)
          have hscp_n := wl_scap_congr hst_n.hdr.cfg
          have hsc_n := wl_scr_congr hst_n.hdr.cfg
          have hco_cap_n := hlay_n.1
          have hocc_c_n := hocc_n.2.1
          have hm_scr_n := wl_carve_scr hmn
          rw [hsc_n] at hm_scr_n
          clear hmn
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hnd_ne : nd ≠ 0xFFFFFFFF#32 := by assumption
                have hnd_nat : nd.toNat ≠ 4294967295 := by
                  intro he; apply hnd_ne; bv_omega
                have hinc_n : hn.inconsistent = 0#64 := by assumption
                have htn_lt : ticks_n.toNat < tlim.toNat := hc
                obtain ⟨hnd_lo, hnd2, hm3⟩ := hnd_ok hnd_nat
                obtain ⟨hgn_lt, hgat, hin_gn, hrl_lt, hnxt_ok⟩ :=
                  hocc_n.2.2.2.2 nd.toNat hnd_lo hnd2 hm3
                have hnd0_n : (BitVec.setWidth 64 nd).toNat = nd.toNat := by bv_omega
                have hnd1_n : (BitVec.setWidth 64 nd + 1#64).toNat = nd.toNat + 1 := by bv_omega
                have hnd2_n : (BitVec.setWidth 64 nd + 2#64).toNat = nd.toNat + 2 := by bv_omega
                have hnd0_arr : (BitVec.setWidth 64 nd).toNat < vsn.scratch_buf.length := by
                  rw [hnd0_n, hscrl_n]; omega
                have hnd1_arr : (BitVec.setWidth 64 nd + 1#64).toNat < vsn.scratch_buf.length := by
                  rw [hnd1_n, hscrl_n]; omega
                have hnd2_arr : (BitVec.setWidth 64 nd + 2#64).toNat < vsn.scratch_buf.length := by
                  rw [hnd2_n, hscrl_n]; omega
                have hgn_r := wl_nd_read (scr := vsn.scratch_buf) 0#32 hnd0_n
                  (by rw [← hnd0_n]; exact hnd0_arr)
                have hrl_r := wl_nd_read (scr := vsn.scratch_buf) 0#32 hnd1_n
                  (by rw [← hnd1_n]; exact hnd1_arr)
                have hnxt_r := wl_nd_read (scr := vsn.scratch_buf) 0xFFFFFFFF#32 hnd2_n
                  (by rw [← hnd2_n]; exact hnd2_arr)
                let gn := vsn.scratch_buf[nd.toNat]?.getD 0#32
                let raw_lit := vsn.scratch_buf[nd.toNat + 1]?.getD 0#32
                let nxt := vsn.scratch_buf[nd.toNat + 2]?.getD 0xFFFFFFFF#32
                have hgn0 : vsn.scratch_buf[nd.toNat]'(by rw [hscrl_n]; omega) = gn := by
                  dsimp only [gn]; rw [List.getElem?_eq_getElem, Option.getD_some]
                have hrl1 : vsn.scratch_buf[nd.toNat + 1]'(by rw [hscrl_n]; omega) = raw_lit := by
                  dsimp only [raw_lit]; rw [List.getElem?_eq_getElem, Option.getD_some]
                have hnxt2 : vsn.scratch_buf[nd.toNat + 2]'(by rw [hscrl_n]; omega) = nxt := by
                  dsimp only [nxt]; rw [List.getElem?_eq_getElem, Option.getD_some]
                have hnxt_ok' : nxt.toNat ≠ 4294967295 →
                    g_len.toNat ≤ nxt.toNat ∧ nxt.toNat + 2 < occ_end ∧
                    (nxt.toNat - g_len.toNat) % 3 = 0 := by
                  unfold WlNodePtrOk at hnxt_ok
                  intro hne
                  rcases hnxt_ok with heq | hbd
                  · exact absurd (congrArg BitVec.toNat heq) hne
                  · exact hbd
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [← hsc_n] at hm_scr_n
                    have hmn_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
                      (by simpa only [arrAtom] using hm_scr_n)
                    clear hm_scr_n
                    have hgn_64 : (BitVec.setWidth 64
                        (vsn.scratch_buf[nd.toNat]'(by rw [hscrl_n]; omega))).toNat = gn.toNat := by
                      rw [hgn0]; bv_omega
                    c0_hcall hEval
                    refine ⟨congAndArityMax, F0, F_cur, hn, vsn, vsn.scratch_buf,
                      g_len.toNat, R, Nat.le_refl _, hst_n.arr_lens, hst_n.core, hok_n.2.1,
                      hst_n.repr_inv, hht_pos, hht_bnd, hgn_64.symm ▸ hgn_lt,
                      by rw [hho_n]; exact hg_ht_le,
                      by rw [hho_n, hscp_n]; exact hht_cap,
                      fun _ _ => rfl, hgn_64.symm ▸ hgat, hseq_n, hgn_64.symm ▸ hin_gn,
                      by rw [hho_n]; exact hht_n,
                      Or.inr ⟨occ_bkt, bkt_off, inq_off, q_off, by rw [hho_n]; exact hlay_n⟩,
                      hmn_pack, ?_⟩
                    intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj hexj
                      hdlj hdj hrefsj hreprj hprefj hseqj hstrj _ hhtj hqj hfrj he2u hmj
                    have hprefj' : ∀ idx < g_len.toNat,
                        (idx < gn.toNat ∨ gn.toNat + 4 ≤ idx) →
                        vsj.scratch_buf[idx]? = vsn.scratch_buf[idx]? := by
                      intro idx hi hdis; exact hprefj idx hi (hgn_64 ▸ hdis)
                    have htk2_n : (ticks_n + 2 : BitVec 64).toNat = ticks_n.toNat + 2 := by bv_omega
                    have hrl_lt' : raw_lit.toNat < 2 * hj.cur_vars.toNat := by
                      rw [hcvj]; exact hrl_lt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hstj : CongCoreState F0 F_cur congEvalGateArrs h0 hj vs0 vsj :=
                            ⟨hlenj, hcorej, hst_n.hdr.trans ⟨hcfgj, hcvj, hflj, harj, htpj,
                              hmcj, hexj, hdlj, hdj⟩, hrefsj.trans hst_n.arena_refs, hreprj⟩
                          exact hQ 20#64 hj vsj mj hstj.hdr.cfg hstj.arr_lens hstj.core hclrj
                            hstj.hdr.cur_vars hstj.hdr.fuel hstj.hdr.arena_len hstj.hdr.tmp_len
                            hstj.hdr.min_clr_len hstj.hdr.extend_len hstj.hdr.delayed_len
                            hstj.hdr.d_eq hstj.arena_refs hstj.repr_inv (Or.inr rfl)
                            (fun _ => he2u hc) hmj
                      · ftactic =>
                          have hokj := wlStOk_of_eval hok_n (by rw [hscp_n]; exact hc_cap) hin_gn
                            hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj hexj hdlj hdj hrefsj
                            hreprj hprefj' hseqj (hgn_64 ▸ hstrj)
                            (by rw [hho_n] at hhtj; exact hhtj)
                            (by rw [hho_n] at hqj; exact hqj)
                            fun idx h1 h2 hdis =>
                              ⟨(hfrj (by simpa using hc) idx h1
                                 (by rw [hho_n]; exact h2) (hgn_64 ▸ hdis)).1,
                               fun o b i q hl => (hfrj (by simpa using hc) idx h1
                                 (by rw [hho_n]; exact h2) (hgn_64 ▸ hdis)).2 o b i q
                                 (by rw [hho_n]; exact hl)⟩
                          refine wp_join_group
                            (fun () mr => ∃ hr vsr,
                              WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
                                q_off ht_off ht_sz_o.toNat occ_end h0 hr vs0 vsr ∧
                              EvHeap hr hp vsr R mr)
                            (fun _ ⟨⟩ mr ⟨hr, vsr, hok_r, hmr⟩ => by
                              rw [hnxt2]
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [htk2_n]; omega
                                · ftactic =>
                                    exact ⟨hr, vsr, by rw [htk2_n]; omega,
                                      by rw [htk2_n]; omega, hnxt_ok',
                                      fun h => absurd h (by rw [htk2_n]; omega),
                                      hok_r, hmr⟩)
                            (fun _ hJrel => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rw [hrl1]
                                    exact wl_relink_step Γ hFind ho_pos hopow hnd_lo hnd2 hm3
                                      hrl_lt' hokj hmj fun mr hrel => hJrel () mr hrel
                                · ftactic => exact ⟨hj, vsj, hokj, hmj⟩)
            · ftactic =>
                exact ⟨hn, vsn, htn_lo, htn_le, htn_eq, hok_n, by
                  rw [← hsc_n] at hm_scr_n
                  exact ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr_n)⟩
            · ftactic =>
                exact ⟨hn, vsn, htn_lo, htn_le, htn_eq, hok_n, by
                  rw [← hsc_n] at hm_scr_n
                  exact ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr_n)⟩
            · ftactic =>
                exact ⟨hn, vsn, htn_lo, htn_le, htn_eq, hok_n, by
                  rw [← hsc_n] at hm_scr_n
                  exact ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr_n)⟩))

/-! ## 3. Worklist Propagation Outer Loop (`wl_inv2Expr` / `wl_inv2_wp`) -/

private def wl_inv2Expr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr reprPtr tlim htOff gLen ctrlOff bktOff inqOff qOff : V i64)
    (occU32 : V i32) (htSzInit ioInit ticksInit goInit : V i64) :
    Expr V L [i64] :=
  .group (sig := [[i64, i64, i64, i64, i64, i32]]) (fun J_outer => .cons (fun p_37 =>
    .group (sig := [[]]) (fun _Js => .cons (fun _p_38 =>
      .group (sig := [[i64]]) (fun _Js => .cons (fun p => .ret (.var p.fst, ())) .nil)
      fun Js =>
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p =>
      .load i64 (.var p.fst) fun ld =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p =>
      .jnz (.var p.fst) (.jump Js.fst (.imm 20, ())) (.jump Js.fst (.imm 1, ()))
    ) .nil) fun Js_1 =>
    .let_ ⟨.add i64, (.var ctrlOff, (.imm 5, ()))⟩ fun p_38 =>
    .let_ ⟨.mul i64, (.var p_38.fst, (.imm 4, ()))⟩ fun p_39 =>
    .let_ ⟨.add i64, (.var scrPtr, (.var p_39.fst, ()))⟩ fun p_40 =>
    .load i32 (.var p_40.fst) fun ld_8 =>
    .let_ ⟨.cmp .ugt i32 .bool rfl, (.var ld_8, (.imm 0, ()))⟩ fun p_41 =>
    .jnz (.var p_41.fst) (
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p_42 =>
      .load i64 (.var p_42.fst) fun ld_9 =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld_9, (.imm 0, ()))⟩ fun p_43 =>
      .jnz (.var p_43.fst) (
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_37.snd.snd.fst, (.var tlim, ()))⟩ fun p_44 =>
        .jnz (.var p_44.fst) (
          .let_ ⟨.add i64, (.var ctrlOff, (.imm 4, ()))⟩ fun p_45 =>
          .let_ ⟨.mul i64, (.var p_45.fst, (.imm 4, ()))⟩ fun p_46 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_46.fst, ()))⟩ fun p_47 =>
          .load i32 (.var p_47.fst) fun ld_10 =>
          .let_ ⟨.add i64, (.var ctrlOff, (.imm 5, ()))⟩ fun p_48 =>
          .let_ ⟨.mul i64, (.var p_48.fst, (.imm 4, ()))⟩ fun p_49 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_49.fst, ()))⟩ fun p_50 =>
          .load i32 (.var p_50.fst) fun ld_11 =>
          .let_ ⟨.zext 32 64, (.var ld_10, ())⟩ fun p_51 =>
          .let_ ⟨.add i64, (.var qOff, (.var p_51.fst, ()))⟩ fun p_52 =>
          .let_ ⟨.mul i64, (.var p_52.fst, (.imm 4, ()))⟩ fun p_53 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_53.fst, ()))⟩ fun p_54 =>
          .load i32 (.var p_54.fst) fun ld_12 =>
          .let_ ⟨.add i64, (.var ctrlOff, (.imm 4, ()))⟩ fun p_55 =>
          .let_ ⟨.mul i64, (.var p_55.fst, (.imm 4, ()))⟩ fun p_56 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_56.fst, ()))⟩ fun p_57 =>
          .let_ ⟨.add i32, (.var ld_10, (.imm 1, ()))⟩ fun p_58 =>
          .let_ ⟨.sub i32, (.var occU32, (.imm 1, ()))⟩ fun p_59 =>
          .let_ ⟨.and i32, (.var p_58.fst, (.var p_59.fst, ()))⟩ fun p_60 =>
          .store (t := i32) (.var p_60.fst) (.var p_57.fst) (
          .let_ ⟨.add i64, (.var ctrlOff, (.imm 5, ()))⟩ fun p_61 =>
          .let_ ⟨.mul i64, (.var p_61.fst, (.imm 4, ()))⟩ fun p_62 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_62.fst, ()))⟩ fun p_63 =>
          .let_ ⟨.sub i32, (.var ld_11, (.imm 1, ()))⟩ fun p_64 =>
          .store (t := i32) (.var p_64.fst) (.var p_63.fst) (
          .let_ ⟨.zext 32 64, (.var ld_12, ())⟩ fun p_65 =>
          .let_ ⟨.add i64, (.var inqOff, (.var p_65.fst, ()))⟩ fun p_66 =>
          .let_ ⟨.mul i64, (.var p_66.fst, (.imm 4, ()))⟩ fun p_67 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_67.fst, ()))⟩ fun p_68 =>
          .store (t := i32) (.imm 0) (.var p_68.fst) (
          .let_ ⟨.zext 32 64, (.var ld_12, ())⟩ fun p_69 =>
          .let_ ⟨.add i64, (.var bktOff, (.var p_69.fst, ()))⟩ fun p_70 =>
          .let_ ⟨.mul i64, (.var p_70.fst, (.imm 4, ()))⟩ fun p_71 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_71.fst, ()))⟩ fun p_72 =>
          .load i32 (.var p_72.fst) fun ld_13 =>
          .let_ ⟨.zext 32 64, (.var ld_12, ())⟩ fun p_73 =>
          .let_ ⟨.add i64, (.var bktOff, (.var p_73.fst, ()))⟩ fun p_74 =>
          .let_ ⟨.mul i64, (.var p_74.fst, (.imm 4, ()))⟩ fun p_75 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_75.fst, ()))⟩ fun p_76 =>
          .store (t := i32) (.imm 4294967295) (.var p_76.fst) (
          wl_ndLoopExpr hp scrPtr reprPtr tlim htOff p_37.fst gLen ctrlOff bktOff occU32
            p_37.snd.snd.snd.snd.snd.fst p_37.snd.snd.fst ld_13 fun ticks_a =>
            wl_growRehashExpr hp scrPtr tlim htOff p_37.fst gLen ctrlOff
              p_37.snd.snd.snd.fst ticks_a p_37.snd.fst p_37.snd.snd.snd.snd.fst
              p_37.snd.snd.snd.snd.snd.fst J_outer.fst))))
        ) (.jump Js_1.fst ())
      ) (.jump Js_1.fst ())
    ) (.jump Js_1.fst ())
  ) .nil) fun Js =>
    .jump Js.fst (.var htSzInit, (.var ioInit, (.var ticksInit,
      (.imm 0, (.var goInit, (.imm 3, ()))))))

private theorem wl_inv2_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {hp g_len ctrl_off tlim io_init ticks_init g_init : BitVec 64} {m2 : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_pos : 0 < g_len.toNat) (hht_pos : 0 < ht_sz) (hht_bnd : ht_sz ≤ congHashMaxSz)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat) (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ occ_bkt = 2 ^ p)
    (hc4_n : (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4)
    (hc5_n : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5)
    (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hhs_n : (BitVec.ofNat 64 ht_sz).toNat = ht_sz)
    (htk_le : ticks_init.toNat ≤ tlim.toNat + 1)
    (hok_2 : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
      q_off ht_off ht_sz occ_end h0 h2 vs0 vs2)
    (hm2 : EvHeap h2 hp vs2 R m2)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (wl_inv2Expr hp h0.scratch_buf h0.repr tlim (BitVec.ofNat 64 ht_off) g_len ctrl_off
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 inq_off) (BitVec.ofNat 64 q_off)
      (BitVec.ofNat 32 occ_bkt) (BitVec.ofNat 64 ht_sz) io_init ticks_init g_init) m2 := by
  have hsc := hok_2.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  unfold congHashMaxSz at hht_bnd
  unfold wl_inv2Expr
  let Inv2 : Tup Val [i64, i64, i64, i64, i64, i32] → Mem 64 → Prop :=
    fun (ht_sz_o, _io, ticks_o, rehashes_o, _go, ep, ()) mo => ∃ ho vso,
      0 < ht_sz_o.toNat ∧ ht_sz_o.toNat ≤ 2 * congHashMaxSz ∧
      ht_sz_o.toNat < 2 ^ 30 ∧ ht_off + ht_sz_o.toNat ≤ h0.scratch_cap.toNat ∧
      rehashes_o.toNat ≤ 4 ∧ ticks_o.toNat ≤ tlim.toNat + 2 ∧
      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off q_off
        ht_off ht_sz_o.toNat occ_end h0 ho vs0 vso ∧ EvHeap ho hp vso R mo
  refine wp_loop_inv Inv2
    (fun (_, _, ticks_o, _, _, _, ()) mo =>
      (tlim.toNat - ticks_o.toNat) * (occ_bkt + 1) +
        ((loadVal mo i32 (h0.scratch_buf + ctrl_off * 4 + 20)).getD 0#32).toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨h2, vs2, by rw [hhs_n]; exact hht_pos,
            by rw [hhs_n]; unfold congHashMaxSz; omega,
            by rw [hhs_n]; omega, by rw [hhs_n]; exact hht_cap,
            Nat.zero_le _, by omega, by rw [hhs_n]; exact hok_2, hm2⟩)
    (fun _ ⟨ht_sz_o, io, ticks_o, rehashes_o, go, ep, ⟨⟩⟩ mo
        ⟨ho, vso, hho_pos, hho_max, hho_bnd, hho_cap, hreh_o, hto_le, hok_o, hmo⟩ iho => by
      have ⟨hsto, _, hlay_o, hseq_o, hht_o, hocc_o⟩ := hok_o
      have hscrl_o : vso.scratch_buf.length = ho.scratch_cap.toNat :=
        hsto.arr_lens .scratch_buf (by decide)
      have hscp_o := wl_scap_congr hsto.hdr.cfg
      have hsc_o := wl_scr_congr hsto.hdr.cfg
      have ⟨_, hc_8_o, _, _, _, _, _, _, _, _, _, ho_max_o, _, _, hcq_o, hqi_o, hib_o, hbh_o,
        hht_cap_o, _, hql_le_o, _⟩ := hlay_o
      unfold congOccBktMax at ho_max_o
      refine wp_join_group
        (fun () mout => ∃ hout vsout, WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt
          bkt_off inq_off q_off ht_off ht_sz_o.toNat occ_end h0 hout vs0 vsout ∧
          EvHeap hout hp vsout R mout)
        (fun _ ⟨⟩ mout ⟨hout, vsout, hok_out, hmout⟩ => by
          sym =>
            fsteps_nogrp
            ftactic => exact wl_exit_ret_wp hok_out.1 hok_out.2.1 hmout hQ)
        (fun _ _ => by
          have hc5_arr : (ctrl_off + 5#64).toNat < vso.scratch_buf.length := by
            rw [hc5_n, hscrl_o]; omega
          have hld_mo : (loadVal mo i32 (h0.scratch_buf + ctrl_off * 4 + 20)).getD 0#32 =
              vso.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32 := by
            rw [← hsc_o]; exact wl_load_c5 hc5_n hc5_arr hmo
          have hm_scr_o := wl_carve_scr hmo
          rw [hsc_o] at hm_scr_o
          clear hmo
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hto_lt : ticks_o.toNat < tlim.toNat := hc
                have hinc0 : ho.inconsistent = 0#64 := by assumption
                have hc5' : ctrl_off.toNat + 5 < vso.scratch_buf.length := by
                  rw [hscrl_o]; omega
                have hql_pos : 0 < (vso.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat := by
                  have hc5_g : 0 < (vso.scratch_buf[ctrl_off.toNat + 5]'hc5').toNat := by
                    assumption
                  rw [List.getElem?_eq_getElem hc5', Option.getD_some]
                  exact hc5_g
                have hsc_o_lt : ho.scratch_cap.toNat < dimacsBound := by
                  rw [hscp_o, ← wl_scap_congr hok_2.1.hdr.cfg]; exact hsc
                have hpop := wl_pop_pres hlay_o hscrl_o hseq_o hht_o hocc_o hql_pos
                rcases hpop with ⟨hb_lt, _, hscrl_p, hlay_p, hseq_p, hht_p, hnd_ptr, hocc_p,
                  hql_dec⟩
                let qh := vso.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32
                let ql := vso.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32
                let b := vso.scratch_buf[q_off + qh.toNat]?.getD 0#32
                obtain ⟨hc4_a, hq_arr, hb_v, hscr_eq, hnd_eq⟩ :=
                  wl_pop_bounds hsc_o_lt hlay_o hscrl_o hc4_n hc5_n hql_pos
                have hc4_o : ctrl_off.toNat + 4 < vso.scratch_buf.length := by rw [hscrl_o]; omega
                have hc4_l : (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o).toNat < occ_bkt := by
                  simpa [List.getElem?_eq_getElem hc4_o] using
                    hlay_o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hq_64 : (BitVec.ofNat 64 q_off).toNat = q_off := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hinq_64 : (BitVec.ofNat 64 inq_off).toNat = inq_off := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hbkt_64 : (BitVec.ofNat 64 bkt_off).toNat = bkt_off := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hq_arr_o : (BitVec.ofNat 64 q_off + BitVec.setWidth 64
                    (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat <
                    vso.scratch_buf.length := by
                  have hzw : (BitVec.setWidth 64
                      (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat < occ_bkt := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hc4_l
                  rw [hscrl_o]; bv_omega
                have hb_lt_o : (vso.scratch_buf[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
                    (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat]'hq_arr_o).toNat <
                    occ_bkt := by
                  have hq_eq_c : (BitVec.ofNat 64 q_off + BitVec.setWidth 64
                      (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat =
                      (BitVec.ofNat 64 q_off + BitVec.setWidth 64
                        (vso.scratch_buf[(ctrl_off + 4).toNat]'hc4_a)).toNat := by
                    rw [wl_getElem_congr hc4_n.symm hc4_o hc4_a]; rfl
                  rw [wl_getElem_congr hq_eq_c hq_arr_o hq_arr]; exact hb_v
                have hinq_arr : (BitVec.ofNat 64 inq_off + BitVec.setWidth 64
                    (vso.scratch_buf[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
                      (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat]'hq_arr_o)).toNat <
                    vso.scratch_buf.length := by
                  have hzw : (BitVec.setWidth 64 (vso.scratch_buf[(BitVec.ofNat 64 q_off +
                      BitVec.setWidth 64
                        (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat]'hq_arr_o)).toNat <
                      occ_bkt := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hb_lt_o
                  rw [hscrl_o]; bv_omega
                have hbkt_arr : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
                    (vso.scratch_buf[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
                      (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat]'hq_arr_o)).toNat <
                    vso.scratch_buf.length := by
                  have hzw : (BitVec.setWidth 64 (vso.scratch_buf[(BitVec.ofNat 64 q_off +
                      BitVec.setWidth 64
                        (vso.scratch_buf[ctrl_off.toNat + 4]'hc4_o)).toNat]'hq_arr_o)).toNat <
                      occ_bkt := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hb_lt_o
                  rw [hscrl_o]; bv_omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i _ pk1 epk1 _ _ _ pk2 epk2 _ _ _ pk3 epk3 _ _ m_new pk4 epk4 _ hm_new
                    subst epk1; subst epk2; subst epk3; subst epk4
                    let scr_p := (((vso.scratch_buf.set (ctrl_off.toNat + 4)
                      ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
                      (ctrl_off.toNat + 5) (ql - 1#32)).set
                      (inq_off + b.toNat) 0#32).set (bkt_off + b.toNat) 0xFFFFFFFF#32
                    let vsp := vso.set .scratch_buf scr_p
                    have hm_pop : EvHeap ho hp vsp R m_new :=
                      wl_pack_scr_same hsto.hdr.cfg (by
                        rw [wl_pop_scr_rw (hc4' := _) (hc5' := _) (hqa' := _)] at hm_new
                        dsimp only [scr_p, qh, ql, b]
                        exact hm_new)
                    have hok_p := wlStOk_with_scr (rs' := ho.res_sz) hok_o hscrl_p hlay_p
                      hseq_p hht_p hocc_p
                    rw [wl_set_res_sz_self ho] at hok_p
                    have hsb_p : vsp.scratch_buf = scr_p :=
                      ArrVals.get_set_self vso .scratch_buf scr_p
                    have hql_lt' : (vsp.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
                        ql.toNat := by
                      rw [hsb_p]; exact hql_dec
                    have hnd_init : (vso.scratch_buf[bkt_off + b.toNat]?.getD
                          0xFFFFFFFF#32).toNat ≠ 4294967295 →
                        g_len.toNat ≤ (vso.scratch_buf[bkt_off + b.toNat]?.getD
                          0xFFFFFFFF#32).toNat ∧
                        (vso.scratch_buf[bkt_off + b.toNat]?.getD
                          0xFFFFFFFF#32).toNat + 2 < occ_end ∧
                        ((vso.scratch_buf[bkt_off + b.toNat]?.getD
                          0xFFFFFFFF#32).toNat - g_len.toNat) % 3 = 0 := by
                      intro hne
                      rcases hnd_ptr with heq | ⟨h1, h2, h3⟩
                      · exact absurd (congrArg BitVec.toNat heq) hne
                      · exact ⟨h1, h2, h3⟩
                    rw [wl_pop_nd_rw (hc4' := _) (hc5' := _) (hqa' := _) hb_lt rfl
                      (by omega) hib_o _]
                    dsimp only [b]
                    exact wl_nd_loop_wp Γ hFind hEval hho_pos hho_bnd hg_ht_le hho_cap hc_cap
                      htlim_le ho_pos hopow hho_n hto_lt hinc0 hnd_init hql_lt' hok_p hm_pop hQ
                      fun ticks_a ha vsa ma hta_lo hta_le hta_eq hoka hma =>
                        wl_grow_rehash_wp Γ hEval hg_pos hho_pos hho_bnd hho_max hg_ht_le hho_cap
                          hc_cap htlim_le hta_lo hta_le hta_eq hreh_o hoka hma hQ
                          fun ht_sz_b ib ticks_b reh_b gb ep_b mb
                              ⟨hb, vsb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
                            iho (ht_sz_b, ib, ticks_b, reh_b, gb, ep_b, ()) mb (by
                              have hsc_b := h9.1.core.caps.scratch_cap_lt
                              unfold dimacsBound at hsc_b
                              have hscp_b := wl_scap_congr h9.1.hdr.cfg
                              have hscrl_b : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
                                h9.1.arr_lens .scratch_buf (by decide)
                              have hc5_b : (ctrl_off + 5#64).toNat < vsb.scratch_buf.length := by
                                rw [hc5_n, hscrl_b, hscp_b]; omega
                              have hql_bnd := h9.2.2.1.2.2.2.2.2.2.2.2.2.2.2
                              exact wl_measure_dec h9.1.hdr.cfg hc5_n hc5_b hld_mo h10 hto_lt
                                hql_bnd.2.2.2.2.2.2.2.2.2.1 h8 h6)
                              ⟨hb, vsb, h1, h2, h3, h4, h5, h7, h9, h10⟩
            · ftactic =>
                exact ⟨ho, vso, hok_o, by
                  rw [← hsc_o] at hm_scr_o
                  exact ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr_o)⟩
            · ftactic =>
                exact ⟨ho, vso, hok_o, by
                  rw [← hsc_o] at hm_scr_o
                  exact ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr_o)⟩
            · ftactic =>
                exact ⟨ho, vso, hok_o, by
                  rw [← hsc_o] at hm_scr_o
                  exact ev_pack_single_heap (a := .scratch_buf) (by decide)
                    (by simpa only [arrAtom] using hm_scr_o)⟩))

/-! ## 4. Main `kissat_congruence_worklist_wp` Theorem -/

/-- Canonical `Func.wp` proof for `kissat_congruence_worklist`. -/
public theorem kissat_congruence_worklist_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec) :
    ∀ args m Q X, congWorklistSpec args m Q X →
      Func.wp Γ kissat_congruence_worklist_body args m Q X := by
  rintro ⟨hp, g_len, ctrl_off, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h0, vs0, scr0, occ_bkt, bkt_off, inq_off, q_off, ht_off, ht_sz, R,
     hlen0, hcore0, hclr0, hrepr0, hg_pos, hht_bnd, hlay0, hseq0, hpref0, hht0, hm0, hQ⟩
  have hsc := hcore0.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hst0 : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs0 :=
    ⟨hlen0, hcore0, UnitHdrFrame.refl h0, rfl, hrepr0⟩
  have ⟨hc_cap, _, _, _, _, _, _, _, _, _,
    ho_pos, ho_max, hopow, hht_pos, hcq, hqi, hib, hbh, hht_cap, _, _, _⟩ := hlay0
  have hg_ht_le : g_len.toNat ≤ ht_off := by omega
  unfold congOccBktMax at ho_max; unfold congHashMaxSz at hht_bnd
  have hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hseq0_buf :
      CongGateSeqOk congAndArityMax F_cur h0.cur_vars.toNat vs0.scratch_buf g_len.toNat 0 :=
    congGateSeqOk_frame_slice (fun idx _ hi => hpref0 idx hi) hseq0
  have hht0_buf : CongHtInv congAndArityMax F_cur h0.cur_vars.toNat vs0.scratch_buf
      vs0.scratch_buf g_len.toNat ht_off ht_sz := fun k hk => by
    rcases hht0 k hk with he | ⟨hg, hin⟩
    · exact Or.inl he
    · exact Or.inr ⟨congGateAt_frame hpref0 hg, congGateInSeq_frame hpref0 hin⟩
  dsimp only [Func.wp, kissat_congruence_worklist_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (tlim, ()) mt => mt = m0 ∧ tlim.toNat ≤ 2 ^ 63 - 1)
        (fun _ ⟨tlim, ⟨⟩⟩ mt ⟨hmt, htlim_le⟩ => by
          subst hmt
          obtain ⟨hc0_a, hc1_a, hc2_a, hc3_a, hc6_a, hc7_a, hc4_n, hc5_n, hho_n, hhs_n,
            _, _, _, hocc_eq, hbkt_eq, hinq_eq, hq_eq, hho_eq, hhs_eq⟩ :=
            wl_ctrl_eqs hsc (by omega) hscrl0 hlay0
          have hc1_n : (ctrl_off + 1#64).toNat = ctrl_off.toNat + 1 := by bv_omega
          have hc2_n : (ctrl_off + 2#64).toNat = ctrl_off.toNat + 2 := by bv_omega
          have hc3_n : (ctrl_off + 3#64).toNat = ctrl_off.toNat + 3 := by bv_omega
          have hc6_n : (ctrl_off + 6#64).toNat = ctrl_off.toNat + 6 := by bv_omega
          have hc7_n : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 := by bv_omega
          have hbkt_eq' : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 1]'(by
              rw [← hc1_n]; exact hc1_a)) = BitVec.ofNat 64 bkt_off := by
            rw [wl_getElem_congr hc1_n.symm _ hc1_a]; exact hbkt_eq
          have hinq_eq' : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 2]'(by
              rw [← hc2_n]; exact hc2_a)) = BitVec.ofNat 64 inq_off := by
            rw [wl_getElem_congr hc2_n.symm _ hc2_a]; exact hinq_eq
          have hq_eq' : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 3]'(by
              rw [← hc3_n]; exact hc3_a)) = BitVec.ofNat 64 q_off := by
            rw [wl_getElem_congr hc3_n.symm _ hc3_a]; exact hq_eq
          have hho_eq' : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 6]'(by
              rw [← hc6_n]; exact hc6_a)) = BitVec.ofNat 64 ht_off := by
            rw [wl_getElem_congr hc6_n.symm _ hc6_a]; exact hho_eq
          have hhs_eq' : BitVec.setWidth 64 (vs0.scratch_buf[ctrl_off.toNat + 7]'(by
              rw [← hc7_n]; exact hc7_a)) = BitVec.ofNat 64 ht_sz := by
            rw [wl_getElem_congr hc7_n.symm _ hc7_a]; exact hhs_eq
          have hm_scr0 := wl_carve_scr hm0
          clear hm0
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hocc_eq, hbkt_eq', hinq_eq', hq_eq', hho_eq', hhs_eq']
              have hm0_pack := ev_pack_single_heap (a := .scratch_buf) (by decide)
                (by simpa only [arrAtom] using hm_scr0)
              clear hm_scr0
              refine wp_loop_inv
                (Inv := fun (i, ()) mi => ∃ hi vsi, i.toNat ≤ occ_bkt ∧
                  CongCoreState F0 F_cur congEvalGateArrs h0 hi vs0 vsi ∧
                  CongLitMarksClear hi.max_vars.toNat vsi.lit_mark ∧
                  CongCtrlLayout hi vsi.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off
                    inq_off q_off ht_off ht_sz ∧
                  CongGateSeqOk congAndArityMax F_cur hi.cur_vars.toNat vsi.scratch_buf
                    g_len.toNat 0 ∧
                  CongHtInv congAndArityMax F_cur hi.cur_vars.toNat vsi.scratch_buf
                    vsi.scratch_buf g_len.toNat ht_off ht_sz ∧
                  (∀ b < i.toNat,
                    vsi.scratch_buf[bkt_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
                  EvHeap hi hp vsi R mi)
                (μ := fun (i, ()) _ => occ_bkt - i.toNat)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h0, vs0, Nat.zero_le _, hst0, hclr0, hlay0, hseq0_buf, hht0_buf,
                        fun _ hb => absurd hb (Nat.not_lt_zero _), hm0_pack⟩)
                (fun _ ⟨i, ⟨⟩⟩ mi ⟨hi, vsi, hi_le, hst_i, hclr_i, hlay_i, hseq_i, hht_i,
                    hbkt_i, hmi⟩ ihi => by
                  have hscrl_i : vsi.scratch_buf.length = hi.scratch_cap.toNat :=
                    hst_i.arr_lens .scratch_buf (by decide)
                  have hscp_i := wl_scap_congr hst_i.hdr.cfg
                  have hsc_i := wl_scr_congr hst_i.hdr.cfg
                  have hm_scr_i := wl_carve_scr hmi
                  rw [hsc_i] at hm_scr_i
                  clear hmi
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have ho_mod : occ_bkt % 2 ^ 32 % 2 ^ 64 = occ_bkt := by omega
                        have hi_lt : i.toNat < occ_bkt := by rw [← ho_mod]; exact hc
                        have hst := wl_phase0_clear_step (by rw [hscp_i]; exact hsc) hlay_i
                          hscrl_i hseq_i hht_i hbkt_i hi_lt
                        rw [show (i + 1 : BitVec 64).toNat = i.toNat + 1 from hst.2.2.1]; omega
                    · ftactic =>
                        have ho_mod : occ_bkt % 2 ^ 32 % 2 ^ 64 = occ_bkt := by omega
                        have hi_lt : i.toNat < occ_bkt := by rw [← ho_mod]; exact hc
                        have hst := wl_phase0_clear_step (by rw [hscp_i]; exact hsc) hlay_i
                          hscrl_i hseq_i hht_i hbkt_i hi_lt
                        rename_i _ pk1 hpk1 _ _ m_new pk2 hpk2 _ hm_new
                        subst pk1; subst pk2
                        let scr_c := (vsi.scratch_buf.set (bkt_off + i.toNat) 0xFFFFFFFF#32).set
                          (inq_off + i.toNat) 0#32
                        have ⟨hst_c, hclr_c⟩ := wl_core_with_scr_same hst_i hclr_i hst.2.2.2.1
                        have hm_c : EvHeap hi hp (vsi.set .scratch_buf scr_c) R m_new :=
                          wl_pack_scr_same hst_i.hdr.cfg (by
                            dsimp only [scr_c]
                            rw [Nat.add_comm bkt_off i.toNat, Nat.add_comm inq_off i.toNat]
                            exact hm_new)
                        have hsb_c : (vsi.set .scratch_buf scr_c).scratch_buf = scr_c :=
                          ArrVals.get_set_self vsi .scratch_buf scr_c
                        refine ⟨hi, vsi.set .scratch_buf scr_c,
                          by rw [show (i + 1 : BitVec 64).toNat = i.toNat + 1 from hst.2.2.1]
                             omega,
                          hst_c, hclr_c, hsb_c ▸ hst.2.2.2.2.1, hsb_c ▸ hst.2.2.2.2.2.1,
                          hsb_c ▸ hst.2.2.2.2.2.2.1,
                          by rw [hsb_c,
                            show (i + 1 : BitVec 64).toNat = i.toNat + 1 from hst.2.2.1]
                             exact hst.2.2.2.2.2.2.2, hm_c⟩
                    · ftactic =>
                        have ho_mod : occ_bkt % 2 ^ 32 % 2 ^ 64 = occ_bkt := by omega
                        have hi_not : ¬ i.toNat < occ_bkt := by rw [← ho_mod]; exact hc
                        have hi_eq : i.toNat = occ_bkt := by omega
                        have hfin := wl_phase0_finalize hlay_i hscrl_i
                          hseq_i hht_i (hi_eq ▸ hbkt_i)
                        rename_i _ pk1 hpk1 _ _ m_new pk2 hpk2 _ hm_new
                        subst pk1; subst pk2
                        let scr_f := (vsi.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set
                          (ctrl_off.toNat + 5) 0#32
                        have hm_f : EvHeap hi hp (vsi.set .scratch_buf scr_f) R m_new :=
                          wl_pack_scr_same hst_i.hdr.cfg (by dsimp only [scr_f]; exact hm_new)
                        have ⟨hst_f, hclr_f⟩ := wl_core_with_scr_same hst_i hclr_i hfin.1
                        have hsb_f : (vsi.set .scratch_buf scr_f).scratch_buf = scr_f :=
                          ArrVals.get_set_self vsi .scratch_buf scr_f
                        have hok_f : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off
                            inq_off q_off ht_off ht_sz g_len.toNat h0 hi vs0
                            (vsi.set .scratch_buf scr_f) :=
                          ⟨hst_f, hclr_f, hsb_f ▸ hfin.2.1, hsb_f ▸ hfin.2.2.1,
                           hsb_f ▸ hfin.2.2.2.1, hsb_f ▸ hfin.2.2.2.2⟩
                        let vsf := vsi.set .scratch_buf scr_f
                        let mf := m_new
                        let Inv1 : Tup Val [i64, i64, i64] → Mem 64 → Prop :=
                          fun (occ_end, ticks, g, ()) m1 => ∃ h1 vs1,
                            g.toNat ≤ g_len.toNat ∧ g_len.toNat ≤ occ_end.toNat ∧
                            occ_end.toNat ≤ ctrl_off.toNat ∧
                            (occ_end.toNat - g_len.toNat) % 3 = 0 ∧
                            ticks.toNat ≤ tlim.toNat + 1 ∧
                            (g.toNat < g_len.toNat →
                              CongGateInSeq vs1.scratch_buf g_len.toNat g.toNat 0) ∧
                            WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off inq_off
                              q_off ht_off ht_sz occ_end.toNat h0 h1 vs0 vs1 ∧
                            EvHeap h1 hp vs1 R m1
                        refine wp_loop_inv Inv1 (fun (_, _, g, ()) _ => g_len.toNat - g.toNat)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨hi, vsf, Nat.zero_le _, Nat.le_refl _,
                                  by rw [← hscp_i] at hc_cap; exact hok_f.2.2.1.2.2.1,
                                  by simp, Nat.zero_le _, (fun h => .here h), hok_f, hm_f⟩)
                          (fun _ ⟨occ_end, ticks, g, ⟨⟩⟩ m1
                              ⟨h1, vs1, hg_le, hoe_lo, hoe_hi, hoe_m3, htk_le, hin_g1,
                                hok_1, hm1⟩ ih1 => by
                            refine wp_join_group
                              (fun () m2 => ∃ h2 vs2, WlStOk F0 F_cur g_len.toNat ctrl_off.toNat
                                occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end.toNat
                                h0 h2 vs0 vs2 ∧ EvHeap h2 hp vs2 R m2)
                              (fun _ ⟨⟩ m2 ⟨h2, vs2, hok_2, hm2⟩ => by
                                simp only [Blocks.get]
                                have h_inv2 := wl_inv2_wp Γ hFind hEval (X := X)
                                  (occ_end := occ_end.toNat) (io_init := i)
                                  (ticks_init := ticks) (g_init := g) hg_pos hht_pos hht_bnd
                                  hg_ht_le hht_cap hc_cap htlim_le ho_pos hopow hc4_n hc5_n hho_n
                                  hhs_n htk_le hok_2 hm2 hQ
                                dsimp only [wl_inv2Expr, wl_ndLoopExpr, wl_growRehashExpr,
                                  wl_rehashExpr, wl_rehashLoopExpr, wl_relinkExpr] at h_inv2
                                exact h_inv2)
                              (fun _ hJp2 => wl_init_step_wp Γ hFind hEval hg_pos hht_pos hht_bnd
                                hg_ht_le hht_cap hc_cap ho_pos hopow htlim_le hho_n hhs_n hg_le
                                hoe_lo hoe_hi hoe_m3 htk_le hin_g1 hok_1 hm1 hQ
                                (hJp2 () m1 ⟨h1, vs1, hok_1, hm1⟩)
                                fun occ_e' ticks' g' me h1 h2 h3 h4 h5 h6 h7 hdec => by
                                  by_cases hlt' : g'.toNat < g_len.toNat
                                  · obtain ⟨he, vse, hoke', hin_ge, hme'⟩ := h6 hlt'
                                    exact ih1 (occ_e', ticks', g', ()) me hdec
                                      ⟨he, vse, h1, h2, h3, h4, h5, fun _ => hin_ge, hoke', hme'⟩
                                  · obtain ⟨he, vse, hoke', hme'⟩ := h7 hlt'
                                    exact ih1 (occ_e', ticks', g', ()) me hdec
                                      ⟨he, vse, h1, h2, h3, h4, h5, fun h => absurd h hlt',
                                       hoke', hme'⟩))))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, by decide⟩
            · ftactic =>
                have h9 : (9223372036854775807 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
                have hnot : ¬ (9223372036854775807 : BitVec 64).toNat < tick_lim.toNat := hc
                exact ⟨rfl, by omega⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
