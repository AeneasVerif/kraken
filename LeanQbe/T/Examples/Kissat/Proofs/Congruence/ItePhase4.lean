/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Phase 4 WP Helper for `kissat_congruence_extract_ites`
(`Proofs.Congruence.ItePhase4`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase4

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1

public abbrev phase4FillAst (wstkPtr wend : BitVec 64)
    (Js_fd : Cont [i64]) (wq : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          qC64 .ult (.var p.1) (.var wend) fun c =>
          Expr.jnz c
            (qBin64 (.mul i64) (.var p.1) (.imm 4) fun off =>
             qBin64 (.add i64) (.var wstkPtr) off fun ptr =>
             Expr.store (t := i32) (.imm 4294967295) ptr
               (qBin64 (.add i64) (.var p.1) (.imm 1) fun pk1 =>
                Expr.jump Js.1 (pk1, ())))
            (Expr.jump Js_fd (.var p.1, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.1 (.var wq, ())

public abbrev phase4InnerAst (hp wvPtr wstkPtr li woff wend : BitVec 64)
    (Js_next : Cont []) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          qC64 .ult (.var p.1) (.var wend) fun c_w =>
          Expr.jnz c_w
            (qBin64 (.mul i64) (.var p.1) (.imm 4) fun off_w =>
             qBin64 (.add i64) (.var wstkPtr) off_w fun ptr_w =>
             qLd32 ptr_w fun w =>
             Expr.group (sig := [[i64, i64]])
               (fun _Js1 => Blocks.cons
                 (fun p' => Expr.jump Js.1 (.var p'.1, .var p'.2.1, ())) Blocks.nil)
               fun Js_wc =>
               qBin32 (.and i32) w (.imm 2147483648) fun msk =>
               qC32 .ne msk (.imm 0) fun c_bin =>
               Expr.jnz c_bin
                 (qBin64 (.mul i64) (.var p.2.1) (.imm 4) fun off_q =>
                  qBin64 (.add i64) (.var wstkPtr) off_q fun ptr_q =>
                  Expr.store w ptr_q
                    (qBin64 (.add i64) (.var p.2.1) (.imm 1) fun wq1 =>
                     qBin64 (.add i64) (.var p.1) (.imm 1) fun wp1 =>
                     Expr.jump Js_wc.1 (wp1, wq1, ())))
                 (qBin64 (.add i64) (.var p.1) (.imm 2) fun wp2 =>
                  Expr.jump Js_wc.1 (wp2, .var p.2.1, ())))
            (qBin64 (.shl i64) (.var li) (.imm 1) fun s1 =>
             qBin64 (.add i64) s1 (.imm 1) fun s2 =>
             qBin64 (.mul i64) s2 (.imm 4) fun s3 =>
             qBin64 (.add i64) (.var wvPtr) s3 fun s4 =>
             qBin64 (.sub i64) (.var p.2.1) (.var woff) fun s5 =>
             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (s5, ()) } fun s6 =>
             Expr.store (.var s6.1) s4
               (Expr.group (sig := [[i64]])
                 (fun _Js_fd => Blocks.cons (fun _ => Expr.jump Js_next ()) Blocks.nil)
                 fun Js_fd =>
                 qC64 .ult (.var p.2.1) (.var wend) fun c_rem =>
                 Expr.jnz c_rem
                   (qBin64 (.add i64) (.var hp) (.imm 464) fun p_wu =>
                    qLd64 p_wu fun old_wu =>
                    qBin64 (.sub i64) (.var wend) (.var p.2.1) fun diff =>
                    qBin64 (.add i64) old_wu diff fun new_wu =>
                    qBin64 (.add i64) (.var hp) (.imm 464) fun p_wu2 =>
                    Expr.store new_wu p_wu2 (phase4FillAst wstkPtr wend Js_fd.1 p.2.1))
                   (Expr.jump Js_fd.1 (.var p.2.1, ())))))
        Blocks.nil)
    fun Js => Expr.jump Js.1 (.var woff, .var woff, ())

public abbrev phase4Ast (hp trPtr wvPtr lim : BitVec 64) (gl : BitVec 32) :
    Expr Val Cont [i32] :=
  qBin64 (.add i64) (.var hp) (.imm 120) fun p_ws =>
  Expr.load i64 p_ws fun wstkPtr =>
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          qC64 .ult (.var p.1) (.var lim) fun c_li =>
          Expr.jnz c_li
            (Expr.group (sig := [[]])
              (fun _Js_n =>
                Blocks.cons
                  (fun _ =>
                    qBin64 (.add i64) (.var p.1) (.imm 1) fun li1 =>
                    Expr.jump Js.1 (li1, ()))
                  Blocks.nil)
              fun Js_next =>
              qBin64 (.mul i64) (.var p.1) (.imm 4) fun off0 =>
              qBin64 (.add i64) (.var trPtr) off0 fun ptr0 =>
              qLd32 ptr0 fun r0 =>
              qC32 .ugt r0 (.imm 0) fun c0 =>
              Expr.jnz c0
                (qBin64 (.xor i64) (.var p.1) (.imm 1) fun li_neg =>
                 qBin64 (.mul i64) li_neg (.imm 4) fun off1 =>
                 qBin64 (.add i64) (.var trPtr) off1 fun ptr1 =>
                 qLd32 ptr1 fun r1 =>
                 qC32 .ugt r1 (.imm 0) fun c1 =>
                 Expr.jnz c1
                   (qBin64 (.shl i64) (.var p.1) (.imm 1) fun o0 =>
                    qBin64 (.mul i64) o0 (.imm 4) fun o1 =>
                    qBin64 (.add i64) (.var wvPtr) o1 fun o2 =>
                    qLd32 o2 fun woff32 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (woff32, ()) }
                      fun p_woff =>
                    qBin64 (.shl i64) (.var p.1) (.imm 1) fun s0 =>
                    qBin64 (.add i64) s0 (.imm 1) fun s1 =>
                    qBin64 (.mul i64) s1 (.imm 4) fun s2 =>
                    qBin64 (.add i64) (.var wvPtr) s2 fun s3 =>
                    qLd32 s3 fun wsz32 =>
                    qZ32 wsz32 fun wsz =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var p_woff.1, wsz, ()) } fun p_wend =>
                    phase4InnerAst hp wvPtr wstkPtr p.1 p_woff.1 p_wend.1 Js_next.1)
                   (Expr.jump Js_next.1 ()))
                (Expr.jump Js_next.1 ()))
            (Expr.ret (.var gl, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, ())

private theorem arrLensOk_set_wv_ws {h : FullHdr} {vs : ArrVals}
    {wv ws : List (BitVec 32)}
    (hl : ArrLensOk h congExtractItesArrs vs)
    (hwv : wv.length = 4 * h.max_vars.toNat) (hws : ws.length = h.wcap.toNat) :
    ArrLensOk h congExtractItesArrs { vs with watch_vec := wv, watch_stk := ws } := by
  intro a ha
  by_cases h1 : a = .watch_vec
  · subst h1; exact hwv
  by_cases h2 : a = .watch_stk
  · subst h2; exact hws
  have ha0 := hl a ha
  cases a <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact ha0

private theorem denseHdrBounds_set_wusable {h : FullHdr} {wu : BitVec 64}
    (hdb : DenseHdrBounds h) : DenseHdrBounds (h.set_wusable wu) :=
  ⟨hdb.max_vars_lt, hdb.arena_cap_lt, hdb.wcap_lt, hdb.cur_vars_le,
    hdb.arena_len_le, hdb.wlen_le, hdb.trail_end_le, hdb.propagated_le⟩

private theorem congCapBounds_set_wusable {h : FullHdr} {wu : BitVec 64}
    (hcb : CongCapBounds h) : CongCapBounds (h.set_wusable wu) :=
  ⟨hcb.scratch_cap_lt, hcb.red_cap_lt⟩

private theorem phase4Fill_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Js_fd : Cont [i64]} {wstkPtr wend wq : BitVec 64} {wcap : Nat}
    {ws0 : List (BitVec 32)} {Rf : Mem 64 → Prop} {m0 : Mem 64}
    (hwc29 : wcap < 2 ^ 29) (hwq_le : wq.toNat ≤ wend.toNat) (hwend_le : wend.toNat ≤ wcap)
    (hws_len : ws0.length = wcap) (hm0 : (array (t := i32) wstkPtr ws0 ⋆ Rf) m0)
    (hJs_fd : ∀ (pk' : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = wcap → (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → ws'[idx]? = ws0[idx]?) →
      (array (t := i32) wstkPtr ws' ⋆ Rf) m' → Js_fd (pk', ()) m') :
    wp Γ Q X (phase4FillAst wstkPtr wend Js_fd wq) m0 := by
  dsimp only [phase4FillAst]
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun (pk, _) => (pk, ())) (fun (pk, _) => wend.toNat - pk.toNat)
    (fun (pk, ws) m =>
      wq.toNat ≤ pk.toNat ∧ pk.toNat ≤ wend.toNat ∧ ws.length = wcap ∧
      (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → ws[idx]? = ws0[idx]?) ∧
      (array (t := i32) wstkPtr ws ⋆ Rf) m) ?_ ?_
  · intro Jp hJp
    sym => fsteps_nogrp; ftactic => exact hJp (wq, ws0) m0 ⟨Nat.le_refl _, hwq_le, hws_len,
      fun _ _ => rfl, hm0⟩
  · rintro Jp ⟨pk, ws⟩ m ⟨hpk_lo, hpk_hi, hlen, hpres, hm⟩ ihp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpk_lt : pk.toNat < wend.toNat := by assumption
          have hidx_len : pk.toNat < ws.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              have hpk1 : (pk + 1#64).toNat = pk.toNat + 1 := by bv_omega
              refine ihp (pk + 1#64, ws.set pk.toNat 4294967295#32) _
                (by dsimp only; rw [hpk1]; omega)
                ⟨by rw [hpk1]; omega, by rw [hpk1]; omega, by simp [hlen], ?_, by framecalc⟩
              intro idx hidx
              rw [List.getElem?_set_ne (by omega)]
              exact hpres idx hidx
      · ftactic => exact hJs_fd pk ws m hlen hpres hm

private theorem phase4Inner_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Js_next : Cont []} {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv_cur ws_cur : List (BitVec 32)}
    {hp wl' wu_cur om' li woff wend : BitVec 64} {Ri : Mem 64 → Prop} {m0 : Mem 64}
    (hdb1 : DenseHdrBounds (((h.set_wlen wl').set_wusable wu_cur).set_oom om'))
    (hli_lt : li.toNat < 2 * h.cur_vars.toNat)
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat ar wv_cur ws_cur)
    (hwoff_eq : woff.toNat = watchOff wv_cur li.toNat)
    (hwend_eq : wend.toNat = watchOff wv_cur li.toNat + watchSize wv_cur li.toNat)
    (hwv_len : wv_cur.length = 4 * h.max_vars.toNat) (hws_len : ws_cur.length = h.wcap.toNat)
    (hm0 : (Eq ((((h.set_wlen wl').set_wusable wu_cur).set_oom om').toBytes.At hp) ⋆
      array (t := i32) h.watch_vec wv_cur ⋆ array (t := i32) h.watch_stk ws_cur ⋆ Ri) m0)
    (hJs_next : ∀ (wu_next : BitVec 64) (wv_next ws_next : List (BitVec 32)) (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl').set_wusable wu_next).set_oom om') →
      wv_next.length = 4 * h.max_vars.toNat → ws_next.length = h.wcap.toNat →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat ar wv_next ws_next →
      (Eq ((((h.set_wlen wl').set_wusable wu_next).set_oom om').toBytes.At hp) ⋆
        array (t := i32) h.watch_vec wv_next ⋆ array (t := i32) h.watch_stk ws_next ⋆ Ri) m' →
      Js_next () m') :
    wp Γ Q X (phase4InnerAst hp h.watch_vec h.watch_stk li woff wend Js_next) m0 := by
  let h1 := ((h.set_wlen wl').set_wusable wu_cur).set_oom om'
  have hmv_lt := hdb1.max_vars_lt
  have hwc_lt := hdb1.wcap_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hdb1.cur_vars_le
  have hwl_le : wl'.toNat ≤ h.wcap.toNat := hdb1.wlen_le
  have hwc29 : h.wcap.toNat < 2 ^ 29 := by
    change h.wcap.toNat < 2 * Ref.dimacsBound at hwc_lt
    unfold Ref.dimacsBound at hwc_lt; omega
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := by
    change h.max_vars.toNat < 2 * Ref.dimacsBound at hmv_lt
    unfold Ref.dimacsBound at hmv_lt; omega
  have hwl29 : wl'.toNat < 2 ^ 29 := by omega
  have ⟨hw_lt29, _, hw_sz32⟩ := ite_watchOff_add_watchSize_lt hdw hwl29 hli_lt
  have hw_le_wl := hdw.layout.bounds li.toNat hli_lt
  have hwoff_le : woff.toNat ≤ wend.toNat := by omega
  have hwend_le : wend.toNat ≤ h.wcap.toNat := by omega
  dsimp only [phase4InnerAst]
  refine wp_while_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun (wp_p, wq_p, _) => (wp_p, wq_p, ())) (fun (wp_p, _, _) => wend.toNat - wp_p.toNat)
    (fun (wp_p, wq_p, ws) m =>
      woff.toNat ≤ wq_p.toNat ∧ wq_p.toNat ≤ wp_p.toNat ∧ wp_p.toNat ≤ wend.toNat ∧
      ws.length = h.wcap.toNat ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar ws li.toNat
        woff.toNat (wq_p.toNat - woff.toNat) ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar ws_cur li.toNat
        wp_p.toNat (wend.toNat - wp_p.toNat) ∧
      (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx → ws[idx]? = ws_cur[idx]?) ∧
      (∀ idx, wp_p.toNat ≤ idx → idx < wend.toNat → ws[idx]? = ws_cur[idx]?) ∧
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.watch_vec wv_cur ⋆
        array (t := i32) h.watch_stk ws ⋆ Ri) m)
    ?_ ?_
  · intro Jp hJp
    rcases hdw with ⟨_, hsl_all⟩
    have hsl0 := hsl_all li.toNat hli_lt
    rw [← hwoff_eq, show watchSize wv_cur li.toNat = wend.toNat - woff.toNat from by omega] at hsl0
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJp (woff, woff, ws_cur) m0
          ⟨Nat.le_refl _, Nat.le_refl _, hwoff_le, hws_len,
            by rw [Nat.sub_self]; exact .empty, hsl0, fun _ _ => rfl, fun _ _ _ => rfl, hm0⟩
  · rintro Jp ⟨wp_p, wq_p, ws⟩ m
      ⟨hwq_lo, hwq_le, hwp_hi, hlen, hsl_q, hsl_rem, hout, hunread, hm⟩ ihp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwp_lt : wp_p.toNat < wend.toNat := by assumption
          have hwp_len : wp_p.toNat < ws.length := by omega
          refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 32))
            (fun (wp', wq', _) => (wp', wq', ()))
            (fun (wp', wq', ws') m' =>
              wp_p.toNat < wp'.toNat ∧
              woff.toNat ≤ wq'.toNat ∧ wq'.toNat ≤ wp'.toNat ∧ wp'.toNat ≤ wend.toNat ∧
              ws'.length = h.wcap.toNat ∧
              DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar ws' li.toNat
                woff.toNat (wq'.toNat - woff.toNat) ∧
              DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar ws_cur li.toNat
                wp'.toNat (wend.toNat - wp'.toNat) ∧
              (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx → ws'[idx]? = ws_cur[idx]?) ∧
              (∀ idx, wp'.toNat ≤ idx → idx < wend.toNat → ws'[idx]? = ws_cur[idx]?) ∧
              (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h.watch_vec wv_cur ⋆
                array (t := i32) h.watch_stk ws' ⋆ Ri) m')
            (fun _ ⟨wp', wq', ws'⟩ m' ⟨hlt, a, b, c, d, e, f, g, hh, hm'⟩ => by
              rw [Blocks.get_here]
              exact ihp (wp', wq', ws') m' (by dsimp only; omega) ⟨a, b, c, d, e, f, g, hh, hm'⟩)
            ?_
          intro Js_wc hJs_wc
          let w := ws[wp_p.toNat]'hwp_len
          have hw_cur : ws_cur[wp_p.toNat]? = some w := by
            rw [← hunread wp_p.toNat (Nat.le_refl _) hwp_lt, List.getElem?_eq_getElem hwp_len]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hw_bin : w &&& 2147483648#32 ≠ 0#32 := by assumption
                generalize hk_rem : wend.toNat - wp_p.toNat = k_rem at hsl_rem
                cases hsl_rem with
                | empty => omega
                | occ =>
                    rename_i hocc _ _ _ hget _ _
                    rw [hw_cur] at hget; injection hget with hw_eq; subst hw_eq
                    exact absurd hocc hw_bin
                | bin =>
                    rename_i rem' _ hbin hns hlt_v hent hget hsl_next
                    rw [hw_cur] at hget; injection hget with hw_eq; subst hw_eq
                    have hwq_len : wq_p.toNat < ws.length := by omega
                    have hwp1 : (wp_p + 1#64).toNat = wp_p.toNat + 1 := by bv_omega
                    have hwq1 : (wq_p + 1#64).toNat = wq_p.toNat + 1 := by bv_omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let ws' := ws.set wq_p.toNat w
                        have hsub_add : woff.toNat + (wq_p.toNat - woff.toNat) = wq_p.toNat := by
                          omega
                        have hsl_q' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                            ws' li.toNat woff.toNat (wq_p.toNat - woff.toNat + 1) := by
                          refine denseWatchSliceOk_append_bin ?_ hsl_q ?_ hbin hns hlt_v hent
                          · intro j hj; rw [List.getElem?_set_ne (by omega)]
                          · rw [hsub_add]; exact List.getElem?_set_self (i := wq_p.toNat) hwq_len
                        refine hJs_wc (wp_p + 1#64, wq_p + 1#64, ws') _
                          ⟨by omega, by omega, by omega, by omega, by simp [ws', hlen],
                            by rw [hwq1, show wq_p.toNat + 1 - woff.toNat =
                              wq_p.toNat - woff.toNat + 1 from by omega]; exact hsl_q',
                            by rw [hwp1, show wend.toNat - (wp_p.toNat + 1) = rem' from by omega]
                               exact hsl_next,
                            ?_, ?_, by framecalc⟩
                        · intro idx hidx; rw [List.getElem?_set_ne (by omega)]; exact hout idx hidx
                        · intro idx hidx1 hidx2
                          rw [List.getElem?_set_ne (by omega)]
                          exact hunread idx (by omega) hidx2
            · ftactic =>
                have hw_occ : w &&& 2147483648#32 = 0#32 := by assumption
                generalize hk_rem : wend.toNat - wp_p.toNat = k_rem at hsl_rem
                cases hsl_rem with
                | empty => omega
                | bin =>
                    rename_i hbin _ _ _ hget _
                    rw [hw_cur] at hget; injection hget with hw_eq; subst hw_eq
                    exact absurd hw_occ hbin
                | occ =>
                    rename_i rem' _ _ _ _ _ _ _ _ hsl_next
                    have hwp2 : (wp_p + 2#64).toNat = wp_p.toNat + 2 := by bv_omega
                    exact hJs_wc (wp_p + 2#64, wq_p, ws) m
                      ⟨by omega, hwq_lo, by omega, by omega, hlen, hsl_q,
                        by rw [hwp2, show wend.toNat - (wp_p.toNat + 2) = rem' from by omega]
                           exact hsl_next,
                        hout, fun idx h1 h2 => hunread idx (by omega) h2, hm⟩
      · ftactic =>
          have hwv_idx : (2 * li.toNat + 1) < wv_cur.length := by
            have := hdb1.cur_vars_le; omega
          have hli_wv : ((li <<< 1 + 1#64) * 4#64).toNat / 4 = 2 * li.toNat + 1 := by bv_omega
          have hli_wv2 : (BitVec.mul (li <<< 1 + 1#64) 4#64).toNat / 4 = 2 * li.toNat + 1 := hli_wv
          have hwv_idx' : ((li <<< 1 + 1#64)).toNat < wv_cur.length := by bv_omega
          let nsz32 := BitVec.truncate 32 (wq_p - woff)
          let wv_next := wv_cur.set (2 * li.toNat + 1) nsz32
          have hnsz_nat : nsz32.toNat = wq_p.toNat - woff.toNat := by
            dsimp only [nsz32]; bv_omega
          refine wp_join_state (ts := [i64])
            (α := BitVec 64 × BitVec 64 × List (BitVec 32)) (fun (pk', _, _) => (pk', ()))
            (fun (_, wu_next, ws_next) m' =>
              DenseHdrBounds (((h.set_wlen wl').set_wusable wu_next).set_oom om') ∧
              ws_next.length = h.wcap.toNat ∧
              (∀ idx, idx < wq_p.toNat ∨ wend.toNat ≤ idx → ws_next[idx]? = ws[idx]?) ∧
              (Eq ((((h.set_wlen wl').set_wusable wu_next).set_oom om').toBytes.At hp) ⋆
                array (t := i32) h.watch_vec wv_next ⋆
                array (t := i32) h.watch_stk ws_next ⋆ Ri) m')
            (fun _ ⟨_, wu_next, ws_next⟩ m' ⟨hdb_n, hws_n, hws_pres, hm'⟩ => by
              rw [Blocks.get_here]
              have hsub_wq : woff.toNat + (wq_p.toNat - woff.toNat) = wq_p.toNat := by omega
              have hwend_sub : watchSize wv_cur li.toNat = wend.toNat - woff.toNat := by omega
              have hwend_add : woff.toNat + watchSize wv_cur li.toNat = wend.toNat := by omega
              have hdw_n : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
                  ar wv_next ws_next := by
                have hnsz_eq : nsz32 = BitVec.ofNat 32 (wq_p.toNat - woff.toNat) :=
                  BitVec.eq_of_toNat_eq (by
                    rw [hnsz_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                rw [show wv_next = wv_cur.set (2 * li.toNat + 1)
                    (BitVec.ofNat 32 (wq_p.toNat - woff.toNat)) from by simp [wv_next, hnsz_eq]]
                refine ite_denseWatchesInv_shrink_slice hdw hli_lt
                  (by omega) (by rw [hwend_sub]; omega) (by omega)
                  (by rw [← hwoff_eq]; exact hsl_q)
                  (fun idx hidx => by rw [← hwoff_eq]; exact hws_pres _ (Or.inl (by omega)))
                  (fun idx hidx => by
                    rw [← hwoff_eq, hwend_add] at hidx
                    rcases hidx with h1 | h2
                    · rw [hws_pres idx (Or.inl (by omega)), hout idx (Or.inl h1)]
                    · rw [hws_pres idx (Or.inr h2), hout idx (Or.inr h2)])
              exact hJs_next wu_next wv_next ws_next m' hdb_n (by simp [wv_next, hwv_len])
                hws_n hdw_n hm')
            ?_
          intro Js_fd hJs_fd
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hwq_lt : wq_p.toNat < wend.toNat := by assumption
                let new_wu := wu_cur + (wend - wq_p)
                have hset_eq : h1.set_wusable new_wu =
                    ((h.set_wlen wl').set_wusable new_wu).set_oom om' :=
                  ite_hdr_set_wusable h wl' wu_cur om' new_wu
                dsimp only
                refine phase4Fill_wp hwc29 (Nat.le_of_lt hwq_lt) hwend_le hlen
                  (Rf := Eq ((((h.set_wlen wl').set_wusable new_wu).set_oom om').toBytes.At hp) ⋆
                    array (t := i32) h.watch_vec wv_next ⋆ Ri)
                  (by rw [← hset_eq]; framecalc) ?_
                intro pk' ws' m' hws' hpres' hm'
                exact hJs_fd (pk', new_wu, ws') m'
                  ⟨denseHdrBounds_set_wusable hdb1, hws', hpres', by framecalc⟩
            · ftactic =>
                exact hJs_fd (wq_p, wu_cur, ws) _ ⟨hdb1, hlen, fun _ _ => rfl, by framecalc⟩

public theorem phase4_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs3 : ArrVals}
    {scr0 : List (BitVec 32)} {hp wl' wu' om' : BitVec 64} {g_len g_cap gl' : BitVec 32}
    {vs_flags vs_arena : List (BitVec 32)} {vs_values8 : List (BitVec 8)}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk)
    (hdm : ¬h.dense_mode = 0#64)
    (hfl_eq : vs3.flags = vs_flags) (hva_eq : vs3.values = vs_values8)
    (har_eq : vs3.arena = vs_arena)
    (hgl_lo : g_len.toNat ≤ gl'.toNat) (hgl_hi : gl'.toNat ≤ g_cap.toNat)
    (hpref : ∀ idx < g_len.toNat, vs3.scratch_buf[idx]? = scr0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs3.scratch_buf gl'.toNat 0)
    (hm3 : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 ⋆ R) m3)
    (hQ : ∀ (ret : BitVec 32) (wlen' wu' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
      DenseHdrBounds h' → ArrLensOk h' congExtractItesArrs vs' →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk →
      vs'.flags = vs_flags → vs'.values = vs_values8 → vs'.arena = vs_arena →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (phase4Ast hp h.tarjan_reach h.watch_vec (h.cur_vars <<< 1) gl') m3 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have ⟨hfl_len, hva_len, har_len, hsc_len, htr_len, hwv_len, hws_len,
      hwr_len, hk1_len, hk2_len⟩ := ite_arrLensOk_gets hlen'
  have htr_len' : vs3.tarjan_reach.length = 2 * h.max_vars.toNat := htr_len
  have hwv_len' : vs3.watch_vec.length = 4 * h.max_vars.toNat := hwv_len
  have hws_len' : vs3.watch_stk.length = h.wcap.toNat := hws_len
  have hmv_lt := hdb'.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hdb'.cur_vars_le
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := by
    change h.max_vars.toNat < 2 * Ref.dimacsBound at hmv_lt
    unfold Ref.dimacsBound at hmv_lt; omega
  have hlim2cv : (h.cur_vars <<< 1).toNat = 2 * h.cur_vars.toNat :=
    Dense.bv64_shl1_toNat (by omega)
  rw [ite_arrSet_unfold] at hm3
  dsimp only [phase4Ast]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i64])
        (α := BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
        (fun (li, _, _, _) => (li, ())) (fun (li, _, _, _) => 2 * h.cur_vars.toNat - li.toNat)
        (fun (li, wu_cur, wv_cur, ws_cur) m =>
          let h2 := ((h.set_wlen wl').set_wusable wu_cur).set_oom om'
          li.toNat ≤ 2 * h.cur_vars.toNat ∧ DenseHdrBounds h2 ∧
          wv_cur.length = 4 * h.max_vars.toNat ∧ ws_cur.length = h.wcap.toNat ∧
          DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
            vs3.arena wv_cur ws_cur ∧
          (Eq (h2.toBytes.At hp) ⋆ array (t := i32) h.flags vs3.flags ⋆
            array (t := i8) h.values vs3.values ⋆ array (t := i32) h.arena vs3.arena ⋆
            array (t := i32) h.scratch_buf vs3.scratch_buf ⋆
            array (t := i32) h.tarjan_reach vs3.tarjan_reach ⋆
            array (t := i32) h.watch_vec wv_cur ⋆ array (t := i32) h.watch_stk ws_cur ⋆
            array (t := i32) h.wsort vs3.wsort ⋆ array (t := i32) h.work_stk1 vs3.work_stk1 ⋆
            array (t := i32) h.work_stk2 vs3.work_stk2 ⋆ R) m)
        ?_ ?_
      · intro Jp hJp
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJp (0#64, wu', vs3.watch_vec, vs3.watch_stk) m3
              ⟨Nat.zero_le _, hdb', hwv_len', hws_len', hdw', by framecalc⟩
      · rintro Jp ⟨li, wu_cur, wv_cur, ws_cur⟩ m
          ⟨hli_le, hdb_cur, hwv_l, hws_l, hdw_cur, hm⟩ ihp
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hli_lt : li.toNat < 2 * h.cur_vars.toNat := by omega
              have hli1 : (li + 1#64).toNat = li.toNat + 1 := by bv_omega
              refine wp_join_state (ts := ([] : List Ty))
                (α := BitVec 64 × List (BitVec 32) × List (BitVec 32)) (fun _ => ())
                (fun (wu_next, wv_next, ws_next) m' =>
                  let h2 := ((h.set_wlen wl').set_wusable wu_next).set_oom om'
                  DenseHdrBounds h2 ∧ wv_next.length = 4 * h.max_vars.toNat ∧
                  ws_next.length = h.wcap.toNat ∧
                  DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
                    vs3.arena wv_next ws_next ∧
                  (Eq (h2.toBytes.At hp) ⋆ array (t := i32) h.flags vs3.flags ⋆
                    array (t := i8) h.values vs3.values ⋆ array (t := i32) h.arena vs3.arena ⋆
                    array (t := i32) h.scratch_buf vs3.scratch_buf ⋆
                    array (t := i32) h.tarjan_reach vs3.tarjan_reach ⋆
                    array (t := i32) h.watch_vec wv_next ⋆ array (t := i32) h.watch_stk ws_next ⋆
                    array (t := i32) h.wsort vs3.wsort ⋆
                    array (t := i32) h.work_stk1 vs3.work_stk1 ⋆
                    array (t := i32) h.work_stk2 vs3.work_stk2 ⋆ R) m')
                (fun _ ⟨wu_next, wv_next, ws_next⟩ m' ⟨d1, d2, d3, d4, hm'⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ihp (li + 1#64, wu_next, wv_next, ws_next) m'
                        (by dsimp only; rw [hli1]; omega)
                        ⟨by rw [hli1]; omega, d1, d2, d3, d4, hm'⟩)
                ?_
              intro Js_next hJs_next
              have htr_l0 : li.toNat < vs3.tarjan_reach.length := by omega
              have hxor_lt : (li ^^^ 1#64).toNat < 2 * h.cur_vars.toNat := by
                have h32 : li.toNat < 2 ^ 32 := by omega
                have h_eq : (li ^^^ 1#64).toNat =
                    (BitVec.ofNat 32 li.toNat ^^^ 1#32).toNat := by
                  simp [BitVec.toNat_xor, Nat.mod_eq_of_lt h32]
                rw [h_eq, cg_bv32_xor1_eq_litNeg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
                exact litNeg_lt hli_lt
              have htr_l1 : (li ^^^ 1#64).toNat < vs3.tarjan_reach.length := by omega
              have hwv_l0 : (2 * li.toNat) < wv_cur.length := by omega
              have hwv_l1 : (2 * li.toNat + 1) < wv_cur.length := by omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    let woff32 := wv_cur[2 * li.toNat]'hwv_l0
                    let wsz32 := wv_cur[2 * li.toNat + 1]'hwv_l1
                    let woff := BitVec.setWidth 64 woff32
                    let wend := woff + BitVec.setWidth 64 wsz32
                    have hwoff_eq : woff.toNat = watchOff wv_cur li.toNat := by
                      unfold watchOff; rw [List.getElem?_eq_getElem hwv_l0, Option.getD_some]
                      have hlt := woff32.isLt
                      dsimp only [woff]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                    have hwl_le : wl'.toNat ≤ h.wcap.toNat := hdb_cur.wlen_le
                    have hwc29 : h.wcap.toNat < 2 ^ 29 := by
                      have hwc := hdb_cur.wcap_lt
                      change h.wcap.toNat < 2 * Ref.dimacsBound at hwc
                      unfold Ref.dimacsBound at hwc; omega
                    have hw_lt29 : watchOff wv_cur li.toNat + watchSize wv_cur li.toNat < 2 ^ 29 :=
                      (ite_watchOff_add_watchSize_lt hdw_cur (by omega) hli_lt).1
                    have hwend_eq : wend.toNat =
                        watchOff wv_cur li.toNat + watchSize wv_cur li.toNat := by
                      have hwsz_eq : wsz32.toNat = watchSize wv_cur li.toNat := by
                        unfold watchSize; rw [List.getElem?_eq_getElem hwv_l1, Option.getD_some]
                      have hwlt := woff32.isLt
                      have hslt := wsz32.isLt
                      dsimp only [wend]
                      rw [BitVec.toNat_add, hwoff_eq, BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (by omega), hwsz_eq, Nat.mod_eq_of_lt (by omega)]
                    refine phase4Inner_wp hdb_cur hli_lt hdw_cur hwoff_eq hwend_eq hwv_l hws_l
                      (by framecalc) ?_
                    intro wu_next wv_next ws_next m' d1 d2 d3 d4 hm'
                    exact hJs_next (wu_next, wv_next, ws_next) m' ⟨d1, d2, d3, d4, by framecalc⟩
                · ftactic =>
                    exact hJs_next (wu_cur, wv_cur, ws_cur) m ⟨hdb_cur, hwv_l, hws_l, hdw_cur, hm⟩
                · ftactic =>
                    exact hJs_next (wu_cur, wv_cur, ws_cur) m ⟨hdb_cur, hwv_l, hws_l, hdw_cur, hm⟩
          · ftactic =>
              let vs_fin : ArrVals := { vs3 with watch_vec := wv_cur, watch_stk := ws_cur }
              let h_fin := ((h.set_wlen wl').set_wusable wu_cur).set_oom om'
              have hlen_fin : ArrLensOk h_fin congExtractItesArrs vs_fin :=
                arrLensOk_set_wv_ws hlen' hwv_l hws_l
              have hdm_fin : h_fin.dense_mode ≠ 0#64 := hdm
              have hmws_fin : ModeWatchesInv F_cur h_fin.cur_vars.toNat h_fin.arena_len.toNat
                  h_fin.wlen.toNat h_fin.dense_mode vs_fin.arena vs_fin.watch_vec
                  vs_fin.watch_stk :=
                ite_denseWatchesInv_to_mode hdm_fin hdw_cur
              refine hQ gl' wl' wu_cur om' vs_fin m hdb_cur hlen_fin hmws_fin
                hfl_eq hva_eq har_eq hgl_lo hgl_hi hpref hseq ?_
              rw [ite_arrSet_unfold]
              framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase4
