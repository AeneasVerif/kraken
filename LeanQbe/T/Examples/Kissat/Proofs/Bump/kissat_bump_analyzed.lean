/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_allow
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_sort_bump_queue
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_variable
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_score_increment
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpAnalyzedHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpPhase1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_bump_analyzed` (`Proofs.Bump.kissat_bump_analyzed`)

Verified against `bumpAnalyzedSpec` (`set_option framecalc.check true`, zero `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem ws_loop_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {k cnt work_stk1 : BitVec 64} {ws : List (BitVec 32)}
    {body : BitVec 32 → Expr Val Cont []} {exitExpr : Expr Val Cont []}
    {Rem : Mem 64 → Prop} {m : Mem 64}
    (hws_len : ws.length < 2 ^ 62) (hk_lt : k.toNat < cnt.toNat → k.toNat < ws.length)
    (hm : (array (t := i32) work_stk1 ws ⋆ Rem) m)
    (hstep : k.toNat < cnt.toNat → ∀ hk : k.toNat < ws.length,
      (k * 4#64).toNat / 4 = k.toNat →
      wp Γ Q X (body (ws[k.toNat]'hk)) m)
    (hexit : cnt.toNat ≤ k.toNat → wp Γ Q X exitExpr m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
               args := (.var k, .var cnt, ()) } fun p_1 =>
       .jnz (.var p_1.fst)
         (.let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var k, .imm 4, ()) } fun p_2 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var work_stk1, .var p_2.fst, ()) } fun p_3 =>
          .load i32 (.var p_3.fst) fun ld => body ld)
         exitExpr) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk : k.toNat < cnt.toNat := by bv_omega
        have hk_w := hk_lt hk
        have hk4 : (k * 4#64).toNat / 4 = k.toNat := by bv_omega
        rw [list_getElem_idx_eq ws hk4 _ hk_w]
        exact hstep hk hk_w hk4
    · ftactic => exact hexit (by bv_omega)

private theorem loop_inc_jump_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Jk : Cont [i64]} {k : BitVec 64} {m : Mem 64}
    (hJk : Jk (k + 1#64, ()) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var k, .imm 1, ()) } fun p =>
       .jump Jk (.var p.fst, ())) m := by
  sym => fsteps_nogrp

private def MtfRem (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (arrs : BumpArrs) (mrk1 : List (BitVec 8))
    (rp2 qp3 qn3 qs3 ws_arr2 sb2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆ Eq (h.At hp) ⋆
    array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark mrk1 ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr rp2 ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev qp3 ⋆
    array (t := i32) h.q_next qn3 ⋆ array (t := i32) h.q_stamp qs3 ⋆
    array (t := i32) h.wsort ws_arr2 ⋆ array64 h.score arrs.score ⋆
    array (t := i32) h.scratch_buf sb2 ⋆ R

private theorem bump_analyzed_mtf_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {P_mtf : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {bv : BitVec 32} {h : FullHdr} {ext1 : List (BitVec 64)}
    {arrs : BumpArrs} {h1 h3 : FullHdr} {mrk1 : List (BitVec 8)}
    {ws2 rp2 ws_arr2 sb2 qp3 qn3 qs3 : List (BitVec 32)}
    {Jk1 : Post []} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hMtf : Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith P_mtf))
    (hP_mtf : P_mtf hp h3 qp3 qn3 qs3 arrs.values
      (BumpMtfRem hp h3 ext1 { arrs with
        mark := mrk1, repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
        wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } R))
    (hl0 : BumpLengthsOk h arrs) (hfr13 : BumpHdrFrame h1 h3)
    (hmcl3 : h3.min_clr_len = h1.min_clr_len)
    (hcv1 : h1.cur_vars = h.cur_vars) (hfl1 : h1.flags = h.flags)
    (hqp3 : qp3.length = arrs.q_prev.length) (hqn3 : qn3.length = arrs.q_next.length)
    (hqs3 : qs3.length = arrs.q_stamp.length)
    (hbv_cv : bv.toNat < h3.cur_vars.toNat) (hbv_fl : bv.toNat < arrs.flags.length)
    (_hbv4 : (bv.setWidth 64 * 4#64).toNat / 4 = bv.toNat)
    (_hfl_lt : arrs.flags.length < 2 ^ 62)
    (hm3 : (array (t := i32) h3.work_stk1 ws2 ⋆ (array (t := i32) h3.flags arrs.flags ⋆
      MtfRem hp h3 ext1 arrs mrk1 rp2 qp3 qn3 qs3 ws_arr2 sb2 R)) m3)
    (hJk1 : ∀ m4,
      (∃ (h4 : FullHdr) (qp4 qn4 qs4 : List (BitVec 32)),
        BumpHdrFrame h1 h4 ∧ h4.min_clr_len = h1.min_clr_len ∧
        qp4.length = arrs.q_prev.length ∧ qn4.length = arrs.q_next.length ∧
        qs4.length = arrs.q_stamp.length ∧
        (BumpMem hp h4 ext1 { arrs with
          mark := mrk1, repr := rp2, q_prev := qp4, q_next := qn4, q_stamp := qs4,
          wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R) m4) →
      Jk1 () m4) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var bv, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
               args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
       .jnz (.var p.fst)
         (.let_ { sig := [i32], code := .zext 32 64, args := (.var bv, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var p.fst, .imm 4, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var h.flags, .var p.fst, ()) } fun p =>
          .load i32 (.var p.fst) fun ld_2 =>
          .let_ { sig := [i32, i32], code := .and i32,
                  args := (.var ld_2, .imm 1, ()) } fun p =>
          .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                  args := (.var p.fst, .imm 0, ()) } fun p =>
          .jnz (.var p.fst)
            (.call (as := [i64, i32]) (bs := []) "kissat_move_to_front"
               (.var hp, .var bv, ()) fun _ => .jump (Jk1, ()).fst ())
            (.jump (Jk1, ()).fst ()))
         (.jump (Jk1, ()).fst ())) m3 := by
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hcv_le := hl0.cur_vars_le
  have hcv3 : h3.cur_vars = h.cur_vars :=
    (congrArg BumpCoreHdrExceptMcl.cur_vars hfr13.core).trans hcv1
  have hfl3 : h3.flags = h.flags := (congrArg FullHdrCfg.flags hfr13.cfg).trans hfl1
  rw [← hcv3, ← hfl3]
  sym =>
    fsteps_nogrp
    · ftactic =>
        dsimp only [MtfRem] at hm3
        have hmtf_ok : MoveToFrontOk h3 qp3 qn3 qs3 arrs.values :=
          { cur_vars_le_qp := by rw [hcv3, hqp3]; exact hl0.q_prev_len ▸ hcv_le
            cur_vars_le_qn := by rw [hcv3, hqn3]; exact hl0.q_next_len ▸ hcv_le
            cur_vars_le_qs := by rw [hcv3, hqs3]; exact hl0.q_stamp_len ▸ hcv_le
            cur_vars2_le_vals := by rw [hcv3, hl0.values_len]; omega
            qp_lt := by rw [hqp3, hl0.q_prev_len]; exact Nat.lt_trans hmv29 (by decide)
            qn_lt := by rw [hqn3, hl0.q_next_len]; exact Nat.lt_trans hmv29 (by decide)
            qs_lt := by rw [hqs3, hl0.q_stamp_len]; exact Nat.lt_trans hmv29 (by decide)
            vals_lt := by rw [hl0.values_len]; omega }
        c0_hcall hMtf
        dsimp only [BumpMtfRem] at hP_mtf
        refine ⟨h3, qp3, qn3, qs3, arrs.values,
          array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h3.mark mrk1 ⋆
            array (t := i32) h3.flags arrs.flags ⋆ array (t := i32) h3.level arrs.level ⋆
            array (t := i32) h3.reason arrs.reason ⋆ array (t := i32) h3.tmp_lits arrs.tmp_lits ⋆
            array (t := i32) h3.repr rp2 ⋆ array (t := i32) h3.arena arrs.arena ⋆
            array (t := i32) h3.heap arrs.heap ⋆ array (t := i32) h3.pos arrs.pos ⋆
            array (t := i32) h3.wsort ws_arr2 ⋆ array (t := i32) h3.work_stk1 ws2 ⋆
            array64 h3.score arrs.score ⋆ array (t := i32) h3.scratch_buf sb2 ⋆ R,
          hmtf_ok, hP_mtf, by framecalc,
          fun qp4 qn4 qs4 qf4 ql4 qcs4 qsi4 qss4 m4 hqp4 hqn4 hqs4 hm4' => ?_⟩
        have hfr34 := bumpHdrFrame_queueHdrSet h3 qf4 ql4 qcs4 qsi4 qss4
        simp only [wp]
        exact hJk1 m4 ⟨_, qp4, qn4, qs4, BumpHdrFrame.trans hfr13 hfr34, hmcl3,
          hqp4.trans hqp3, hqn4.trans hqn3, hqs4.trans hqs3, by framecalc⟩
    · ftactic =>
        dsimp only [MtfRem] at hm3
        exact ⟨h3, qp3, qn3, qs3, hfr13, hmcl3, hqp3, hqn3, hqs3, by unfold BumpMem; framecalc⟩

private theorem bump_analyzed_mtf_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P_p2 : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {P_mtf : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop}
    {allow_reasons : Bool} {hp cnt : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {h1 : FullHdr} {ext1 : List (BitVec 64)}
    {mrk1 : List (BitVec 8)} {ws1 ws2 rp2 ws_arr2 sb2 : List (BitVec 32)}
    {Jret : Post []} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hP2_step : ∀ {hp0 : BitVec 64} {ha hb : FullHdr} {Ra : Mem 64 → Prop},
      BumpHdrFrame ha hb → hb.min_clr_len = ha.min_clr_len → P_p2 hp0 ha Ra → P_p2 hp0 hb Ra)
    (hP_mtf : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_mtf hp0 h0 arrs0.q_prev arrs0.q_next arrs0.q_stamp arrs0.values
        (BumpMtfRem hp0 h0 ext0 arrs0 R0))
    (hMtf : Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith P_mtf))
    (hl0 : BumpLengthsOk h arrs)
    (hp1 : BumpPhase1PostW W2b allow_reasons hp h ext arrs h1 ext1 mrk1 ws1)
    (hP2 : P_p2 hp h1 R)
    (hcnt : cnt = h1.min_clr_len)
    (hws2_len : ws2.length = ws1.length) (hrp2_len : rp2.length = arrs.repr.length)
    (hws_arr2_len : ws_arr2.length = arrs.wsort.length)
    (hsb2_len : sb2.length = arrs.scratch_buf.length)
    (hws2_cov : ∀ k < h1.min_clr_len.toNat, (ws2[k]?.getD 0#32).toNat < h1.cur_vars.toNat)
    (hcov2 : BumpMarksCov h1 mrk1 ws1 → BumpMarksCov h1 mrk1 ws2)
    (hm2 : (BumpMem hp h1 ext1 { arrs with
      mark := mrk1, repr := rp2, wsort := ws_arr2,
      work_stk1 := ws2, scratch_buf := sb2 } ⋆ R) m2)
    (hQ : ∀ h' ext' arrs' m', BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' →
      (BumpMem hp h' ext' arrs' ⋆ R) m' → Q () m')
    (hJret : ∀ m_end, Q () m_end → Jret () m_end) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js_2 => .cons (fun p =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (.var p.fst, .var cnt, ()) } fun p_1 =>
        .jnz (.var p_1.fst)
          (.let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.fst, .imm 4, ()) } fun p_2 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var h.work_stk1, .var p_2.fst, ()) } fun p_3 =>
           .load i32 (.var p_3.fst) fun ld =>
           .group (sig := [[]]) (fun _Js => .cons (fun _ =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p.fst, .imm 1, ()) } fun p =>
             .jump Js_2.fst (.var p.fst, ())) .nil) fun Js =>
           .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
           .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                   args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
           .jnz (.var p.fst)
             (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
              .let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var p.fst, .imm 4, ()) } fun p =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var h.flags, .var p.fst, ()) } fun p =>
              .load i32 (.var p.fst) fun ld_2 =>
              .let_ { sig := [i32, i32], code := .and i32,
                      args := (.var ld_2, .imm 1, ()) } fun p =>
              .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                      args := (.var p.fst, .imm 0, ()) } fun p =>
              .jnz (.var p.fst)
                (.call (as := [i64, i32]) (bs := []) "kissat_move_to_front"
                   (.var hp, .var ld, ()) fun _ => .jump Js.fst ())
                (.jump Js.fst ()))
             (.jump Js.fst ()))
          (.jump (Jret, ()).fst ())) .nil)
        fun Js => .jump Js.fst (.imm 0, ())) m2 := by
  subst hcnt
  have hcv1 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hp1.hdr.core
  have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hp1.hdr.cfg
  have hfl_p : h1.flags = h.flags := congrArg FullHdrCfg.flags hp1.hdr.cfg
  have hws1_p : h1.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hp1.hdr.cfg
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hcv_le := hl0.cur_vars_le
  have hmcl_ws2 : h1.min_clr_len.toNat ≤ ws2.length := by
    rw [hws2_len, hp1.ws1_len]; have := hp1.mcl_le; rw [hcv1] at this; omega
  have hws2_lt : ws2.length < 2 ^ 62 := by
    rw [hws2_len, hp1.ws1_len]; have := hl0.max_vars_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
  have hfl_lt : arrs.flags.length < 2 ^ 62 := by
    rw [hl0.flags_len]; have := hl0.max_vars_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) m3 => ∃ (h3 : FullHdr) (qp3 qn3 qs3 : List (BitVec 32)),
      BumpHdrFrame h1 h3 ∧ h3.min_clr_len = h1.min_clr_len ∧
      k.toNat ≤ h1.min_clr_len.toNat ∧
      qp3.length = arrs.q_prev.length ∧ qn3.length = arrs.q_next.length ∧
      qs3.length = arrs.q_stamp.length ∧
      (BumpMem hp h3 ext1 { arrs with
        mark := mrk1, repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
        wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R) m3)
    (fun (k, ()) _ => h1.min_clr_len.toNat - k.toNat)
    (fun Jk hJk => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨h1, arrs.q_prev, arrs.q_next, arrs.q_stamp, BumpHdrFrame.refl h1, rfl,
            Nat.zero_le _, rfl, rfl, rfl, hm2⟩)
    (fun Jk (k, ()) m3 ⟨h3, qp3, qn3, qs3, hfr13, hmcl3, hk_le, hqp3, hqn3, hqs3, hm3⟩ ihk => ?_)
  rw [Blocks.get_here]; dsimp only
  have hcv31 : h3.cur_vars = h1.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr13.core
  have hmv31 : h3.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hfr13.cfg
  have hfl3_p : h3.flags = h.flags := (congrArg FullHdrCfg.flags hfr13.cfg).trans hfl_p
  have hws13_p : h3.work_stk1 = h.work_stk1 :=
    (congrArg FullHdrCfg.work_stk1 hfr13.cfg).trans hws1_p
  rw [← hws13_p]
  have hrem : (array (t := i32) h3.work_stk1 ws2 ⋆ (array (t := i32) h3.flags arrs.flags ⋆
      MtfRem hp h3 ext1 arrs mrk1 rp2 qp3 qn3 qs3 ws_arr2 sb2 R)) m3 := by
    dsimp only [MtfRem]; unfold BumpMem at hm3; framecalc
  clear hm3
  refine ws_loop_step_wp hws2_lt (fun hk => by omega) hrem (fun hk_lt hk_ws2 _ => ?_)
    (fun hge => ?_)
  · have hbv_cv : (ws2[k.toNat]'hk_ws2).toNat < h3.cur_vars.toNat := by
      rw [hcv31]
      have h1' := hws2_cov k.toNat hk_lt
      rwa [List.getElem?_eq_getElem hk_ws2, Option.getD_some] at h1'
    have hbv4 : ((ws2[k.toNat]'hk_ws2).setWidth 64 * 4#64).toNat / 4 =
        (ws2[k.toNat]'hk_ws2).toNat := by
      rw [BitVec.toNat_mul, bv32_setWidth64_toNat]
      have := (ws2[k.toNat]'hk_ws2).isLt; bv_omega
    have hbv_fl : (ws2[k.toNat]'hk_ws2).toNat < arrs.flags.length := by
      rw [hl0.flags_len]; rw [hcv31, hcv1] at hbv_cv; omega
    refine wp_join_group (ts := [])
      (fun _ m4 => ∃ (h4 : FullHdr) (qp4 qn4 qs4 : List (BitVec 32)),
        BumpHdrFrame h1 h4 ∧ h4.min_clr_len = h1.min_clr_len ∧
        qp4.length = arrs.q_prev.length ∧ qn4.length = arrs.q_next.length ∧
        qs4.length = arrs.q_stamp.length ∧
        (BumpMem hp h4 ext1 { arrs with
          mark := mrk1, repr := rp2, q_prev := qp4, q_next := qn4, q_stamp := qs4,
          wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R) m4) ?_ ?_
    · intro _ _ m4 ⟨h4, qp4, qn4, qs4, hfr14, hmcl4, hqp4, hqn4, hqs4, hm4⟩
      rw [Blocks.get_here]
      exact loop_inc_jump_wp (ihk (k + 1#64, ()) m4 (by bv_omega)
        ⟨h4, qp4, qn4, qs4, hfr14, hmcl4, by bv_omega, hqp4, hqn4, hqs4, hm4⟩)
    · intro Jk1 hJk1
      have hmcl_le3 : h3.min_clr_len.toNat ≤ h3.max_vars.toNat := by
        have := hl0.cur_vars_le; rw [hmcl3, hmv31, hmv1]
        have := hp1.mcl_le; rw [hcv1] at this; omega
      have h03 := BumpHdrFrame.trans hp1.hdr hfr13
      have hmv30 : h3.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars h03.cfg
      have hsc30 : h3.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap h03.cfg
      have hl3 : BumpLengthsOk h3 { arrs with
          mark := mrk1, repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
          wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } :=
        { bumpLengthsOk_congr_hdr hl0 h03 hmcl_le3 with
          mark_len := by rw [hmv30]; exact hp1.mrk_len
          repr_len := by rw [hmv30, hrp2_len]; exact hl0.repr_len
          q_prev_len := by rw [hmv30, hqp3]; exact hl0.q_prev_len
          q_next_len := by rw [hmv30, hqn3]; exact hl0.q_next_len
          q_stamp_len := by rw [hmv30, hqs3]; exact hl0.q_stamp_len
          wsort_len := by rw [hmv30, hws_arr2_len]; exact hl0.wsort_len
          work_stk1_len := by rw [hmv30, hws2_len]; exact hp1.ws1_len
          scratch_buf_len := by rw [hsc30, hsb2_len]; exact hl0.scratch_buf_len }
      exact bump_analyzed_mtf_step_wp (arrs := arrs) hMtf
        (hP_mtf hp h3 ext1 { arrs with
            mark := mrk1, repr := rp2, q_prev := qp3, q_next := qn3,
            q_stamp := qs3, wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 }
          R hl3 hp1.m6 (hP2_step hfr13 hmcl3 hP2))
        hl0 hfr13 hmcl3 hcv1 hfl_p hqp3 hqn3 hqs3 hbv_cv hbv_fl hbv4 hfl_lt hrem
        (fun m4 h4 => hJk1 () m4 h4)
  · dsimp only [MtfRem] at hrem
    have hm3 : (BumpMem hp h3 ext1 { arrs with
        mark := mrk1, repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
        wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R) m3 := by
      unfold BumpMem; framecalc
    have hcov3 : ∀ k < h3.min_clr_len.toNat,
        (ws2[k]?.getD 0#32).toNat < h3.cur_vars.toNat := by
      intro k hk; rw [hcv31]; rw [hmcl3] at hk; exact hws2_cov k hk
    have hcov_end : BumpMarksCov h1 mrk1 ws1 → BumpMarksCov h3 mrk1 ws2 := by
      intro hc0
      exact bumpMarksCov_congr_hdr hcv31 hmv31 hmcl3 (hcov2 hc0)
    simp only [wp]
    exact hJret m3 (hQ h3 ext1
      { arrs with
        mark := mrk1, repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
        wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 }
      m3 (bumpAnalyzedPostW_of_mtf hl0 hp1 hfr13 hmcl3 hws2_len hrp2_len
        hws_arr2_len hsb2_len hqp3 hqn3 hqs3 hcov_end hcov3) hm3)

private theorem bump_analyzed_mtf_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P_p2 : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {P_sort : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop}
    {P_mtf : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop}
    {allow_reasons : Bool} {hp cnt : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {h1 : FullHdr} {ext1 : List (BitVec 64)}
    {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Jret : Post []} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hP2_step : ∀ {hp0 : BitVec 64} {ha hb : FullHdr} {Ra : Mem 64 → Prop},
      BumpHdrFrame ha hb → hb.min_clr_len = ha.min_clr_len → P_p2 hp0 ha Ra → P_p2 hp0 hb Ra)
    (hP_sort : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_sort hp0 h0 arrs0.q_stamp arrs0.work_stk1 arrs0.repr arrs0.wsort arrs0.scratch_buf
        (BumpSortRem hp0 h0 ext0 arrs0 R0))
    (hP_mtf : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_mtf hp0 h0 arrs0.q_prev arrs0.q_next arrs0.q_stamp arrs0.values
        (BumpMtfRem hp0 h0 ext0 arrs0 R0))
    (hSort : Γ.Has "kissat_sort_bump_queue" (SortBumpQueueSpecWith P_sort))
    (hMtf : Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith P_mtf))
    (hl0 : BumpLengthsOk h arrs)
    (hp1 : BumpPhase1PostW W2b allow_reasons hp h ext arrs h1 ext1 mrk1 ws1)
    (hP2 : P_p2 hp h1 R)
    (hcnt : cnt = h1.min_clr_len)
    (hm1 : (BumpMem hp h1 ext1 { arrs with mark := mrk1, work_stk1 := ws1 } ⋆ R) m1)
    (hQ : ∀ h' ext' arrs' m', BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' →
      (BumpMem hp h' ext' arrs' ⋆ R) m' → Q () m')
    (hJret : ∀ m_end, Q () m_end → Jret () m_end) :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Js_1 => .cons (fun _ =>
        .group (sig := [[i64]]) (fun Js_2 => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.fst, .var cnt, ()) } fun p_1 =>
          .jnz (.var p_1.fst)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.fst, .imm 4, ()) } fun p_2 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var h.work_stk1, .var p_2.fst, ()) } fun p_3 =>
             .load i32 (.var p_3.fst) fun ld =>
             .group (sig := [[]]) (fun _Js => .cons (fun _ =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var p.fst, .imm 1, ()) } fun p =>
               .jump Js_2.fst (.var p.fst, ())) .nil) fun Js =>
             .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
             .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                     args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
             .jnz (.var p.fst)
               (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.fst, .imm 4, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var h.flags, .var p.fst, ()) } fun p =>
                .load i32 (.var p.fst) fun ld_2 =>
                .let_ { sig := [i32, i32], code := .and i32,
                        args := (.var ld_2, .imm 1, ()) } fun p =>
                .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                        args := (.var p.fst, .imm 0, ()) } fun p =>
                .jnz (.var p.fst)
                  (.call (as := [i64, i32]) (bs := []) "kissat_move_to_front"
                     (.var hp, .var ld, ()) fun _ => .jump Js.fst ())
                  (.jump Js.fst ()))
               (.jump Js.fst ()))
            (.jump (Jret, ()).fst ())) .nil)
          fun Js => .jump Js.fst (.imm 0, ())) .nil)
        fun Js =>
        .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                args := (.var cnt, .var h.cur_vars, ()) } fun p =>
        .jnz (.var p.fst)
          (.call (as := [i64, i64]) (bs := []) "kissat_sort_bump_queue"
             (.var hp, .var cnt, ()) fun _ => .jump Js.fst ())
          (.jump Js.fst ())) m1 := by
  subst hcnt
  have hcv1 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hp1.hdr.core
  have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hp1.hdr.cfg
  have hsc1 : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hp1.hdr.cfg
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hsc28 : h.scratch_cap.toNat < 2 ^ 28 := hl0.scratch_cap_lt
  have hcv_le := hl0.cur_vars_le
  have hws1_lt : ws1.length < 2 ^ 62 := by rw [hp1.ws1_len]; omega
  refine wp_join_group (ts := [])
    (fun _ m2 => ∃ ws2 rp2 ws_arr2 sb2,
      ws2.length = ws1.length ∧ rp2.length = arrs.repr.length ∧
      ws_arr2.length = arrs.wsort.length ∧ sb2.length = arrs.scratch_buf.length ∧
      (∀ k < h1.min_clr_len.toNat, (ws2[k]?.getD 0#32).toNat < h1.cur_vars.toNat) ∧
      (BumpMarksCov h1 mrk1 ws1 → BumpMarksCov h1 mrk1 ws2) ∧
      (BumpMem hp h1 ext1 { arrs with
        mark := mrk1, repr := rp2, wsort := ws_arr2,
        work_stk1 := ws2, scratch_buf := sb2 } ⋆ R) m2) ?_ ?_
  · intro _ _ m2 ⟨ws2, rp2, ws_arr2, sb2, hws2_len, hrp2_len, hws_arr2_len, hsb2_len,
        hws2_cov, hcov2, hm2⟩
    rw [Blocks.get_here]; dsimp only
    exact bump_analyzed_mtf_loop_wp (P_p2 := P_p2) hP2_step hP_mtf hMtf hl0 hp1 hP2 rfl
      hws2_len hrp2_len hws_arr2_len hsb2_len hws2_cov hcov2 hm2 hQ hJret
  · intro Js_mtf hJs_mtf
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsb_pre : SortBumpQueuePre h1 arrs.q_stamp ws1 arrs.repr arrs.wsort
              arrs.scratch_buf h1.min_clr_len :=
            { n_le_cv := hp1.mcl_le
              cv_le_qs := by rw [hcv1, hl0.q_stamp_len]; exact hcv_le
              n_le_ana := by rw [hp1.ws1_len]; have := hp1.mcl_le; rw [hcv1] at this; omega
              n2_le_rp := by rw [hl0.repr_len]; have := hp1.mcl_le; rw [hcv1] at this; omega
              rp_even := by rw [hl0.repr_len]; exact Nat.mul_mod_right 2 _
              n2_le_ws := by rw [hl0.wsort_len]; have := hp1.mcl_le; rw [hcv1] at this; omega
              ws_even := by rw [hl0.wsort_len]; exact Nat.mul_mod_right 2 _
              scap_le_sb := by rw [hsc1, hl0.scratch_buf_len]; exact Nat.le_refl _
              qs_lt := by rw [hl0.q_stamp_len]; omega
              ana_lt := hws1_lt
              rp_lt := by rw [hl0.repr_len]; omega
              ws_lt := by rw [hl0.wsort_len]; omega
              sb_lt := by rw [hl0.scratch_buf_len]; omega
              n_lt32 := by have := hp1.mcl_le; rw [hcv1] at this; omega
              cov := hp1.ws1_cov }
          have hmcl_le1 : h1.min_clr_len.toNat ≤ h1.max_vars.toNat := by
            have := hl0.cur_vars_le; rw [hmv1]; have := hp1.mcl_le; rw [hcv1] at this; omega
          have hl1 := bumpLengthsOk_upd_mrk_ws1 hl0 hp1.hdr hmcl_le1 hp1.mrk_len hp1.ws1_len
          have hPs := hP_sort hp h1 ext1 { arrs with mark := mrk1, work_stk1 := ws1 } R
            hl1 hp1.m6 hP2
          dsimp only [BumpSortRem] at hPs
          c0_hcall hSort
          refine ⟨h1, arrs.q_stamp, ws1, arrs.repr, arrs.wsort, arrs.scratch_buf,
            array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h1.values arrs.values ⋆
              array (t := i8) h1.mark mrk1 ⋆ array (t := i32) h1.flags arrs.flags ⋆
              array (t := i32) h1.level arrs.level ⋆ array (t := i32) h1.reason arrs.reason ⋆
              array (t := i32) h1.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h1.arena arrs.arena ⋆
              array (t := i32) h1.heap arrs.heap ⋆ array (t := i32) h1.pos arrs.pos ⋆
              array (t := i32) h1.q_prev arrs.q_prev ⋆ array (t := i32) h1.q_next arrs.q_next ⋆
              array64 h1.score arrs.score ⋆ R,
            hsb_pre, hPs, by framecalc, fun ws2 rp2 ws_arr2 sb2 m2 hpost hm2' => ?_⟩
          have hcov2 : BumpMarksCov h1 mrk1 ws1 → BumpMarksCov h1 mrk1 ws2 := by
            intro hc0
            exact bumpMarksCov_sort (hmv1 ▸ hp1.ws1_len)
              (hmv1 ▸ (hpost.ana_len.trans hp1.ws1_len))
              (by rw [hcv1, hmv1]; exact hcv_le) hc0 hpost.perm hpost.cov
          simp only [wp]
          exact hJs_mtf () m2 ⟨ws2, rp2, ws_arr2, sb2, hpost.ana_len, hpost.rp_len,
            hpost.ws_len, hpost.sb_len, hpost.cov, hcov2, by framecalc⟩
      · ftactic =>
          have h1' := hp1.mcl_le; rw [hcv1] at h1'; omega

private def VsidsRem (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (arrs : BumpArrs) (mrk1 : List (BitVec 8))
    (hp2 ps2 : List (BitVec 32)) (sc2 : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆ Eq (h.At hp) ⋆
    array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark mrk1 ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap hp2 ⋆
    array (t := i32) h.pos ps2 ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array64 h.score sc2 ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

private theorem bump_analyzed_vsids_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {P_bv : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {bv : BitVec 32} {h : FullHdr} {ext1 : List (BitVec 64)}
    {arrs : BumpArrs} {h1 h2 : FullHdr} {mrk1 : List (BitVec 8)}
    {ws1 hp2 ps2 : List (BitVec 32)} {sc2 : List (BitVec 64)}
    {Jk1 : Post []} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hBumpVar : Γ.Has "kissat_bump_variable" (BumpVariableSpecWith P_bv))
    (hP_bv : P_bv hp h2 hp2 ps2 sc2
      (BumpBvRem hp h2 ext1
        { arrs with mark := mrk1, heap := hp2, pos := ps2, work_stk1 := ws1, score := sc2 } R))
    (hl0 : BumpLengthsOk h arrs) (hfr12 : BumpHdrFrame h1 h2)
    (hmcl2 : h2.min_clr_len = h1.min_clr_len)
    (hcv1 : h1.cur_vars = h.cur_vars) (hfl1 : h1.flags = h.flags)
    (hhp2 : hp2.length = arrs.heap.length) (hps2 : ps2.length = arrs.pos.length)
    (hsc2 : sc2.length = arrs.score.length)
    (hbv_cv : bv.toNat < h2.cur_vars.toNat) (hbv_fl : bv.toNat < arrs.flags.length)
    (_hbv4 : (bv.setWidth 64 * 4#64).toNat / 4 = bv.toNat)
    (_hfl_lt : arrs.flags.length < 2 ^ 62)
    (hm2 : (array (t := i32) h2.work_stk1 ws1 ⋆ (array (t := i32) h2.flags arrs.flags ⋆
      VsidsRem hp h2 ext1 arrs mrk1 hp2 ps2 sc2 R)) m2)
    (hJk1 : ∀ m3,
      (∃ (h3 : FullHdr) (hp3 ps3 : List (BitVec 32)) (sc3 : List (BitVec 64)),
        BumpHdrFrame h1 h3 ∧ h3.min_clr_len = h1.min_clr_len ∧
        hp3.length = arrs.heap.length ∧ ps3.length = arrs.pos.length ∧
        sc3.length = arrs.score.length ∧
        (BumpMem hp h3 ext1 { arrs with
          mark := mrk1, heap := hp3, pos := ps3, work_stk1 := ws1, score := sc3 } ⋆ R) m3) →
      Jk1 () m3) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var bv, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
               args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
       .jnz (.var p.fst)
         (.let_ { sig := [i32], code := .zext 32 64, args := (.var bv, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var p.fst, .imm 4, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var h.flags, .var p.fst, ()) } fun p =>
          .load i32 (.var p.fst) fun ld_2 =>
          .let_ { sig := [i32, i32], code := .and i32,
                  args := (.var ld_2, .imm 1, ()) } fun p =>
          .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                  args := (.var p.fst, .imm 0, ()) } fun p =>
          .jnz (.var p.fst)
            (.call (as := [i64, i32]) (bs := []) "kissat_bump_variable"
               (.var hp, .var bv, ()) fun _ => .jump (Jk1, ()).fst ())
            (.jump (Jk1, ()).fst ()))
         (.jump (Jk1, ()).fst ())) m2 := by
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hcv_le := hl0.cur_vars_le
  have hcv2 : h2.cur_vars = h.cur_vars :=
    (congrArg BumpCoreHdrExceptMcl.cur_vars hfr12.core).trans hcv1
  have hfl2 : h2.flags = h.flags := (congrArg FullHdrCfg.flags hfr12.cfg).trans hfl1
  rw [← hcv2, ← hfl2]
  sym =>
    fsteps_nogrp
    · ftactic =>
        dsimp only [VsidsRem] at hm2
        have hbv_ok : BumpVarOk h2 hp2 ps2 sc2 :=
          { cur_vars_lt := by rw [hcv2]; omega
            hp_len := by rw [hcv2, hhp2, hl0.heap_len_arr]; exact hcv_le
            ps_len := by rw [hcv2, hps2, hl0.pos_len]; exact hcv_le
            sc_len := by rw [hcv2, hsc2, hl0.score_len]; exact hcv_le
            sc_lt := by rw [hsc2, hl0.score_len]; omega }
        c0_hcall hBumpVar
        dsimp only [BumpBvRem] at hP_bv
        refine ⟨h2, hp2, ps2, sc2,
          array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h2.values arrs.values ⋆
            array (t := i8) h2.mark mrk1 ⋆ array (t := i32) h2.flags arrs.flags ⋆
            array (t := i32) h2.level arrs.level ⋆ array (t := i32) h2.reason arrs.reason ⋆
            array (t := i32) h2.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h2.repr arrs.repr ⋆
            array (t := i32) h2.arena arrs.arena ⋆ array (t := i32) h2.q_prev arrs.q_prev ⋆
            array (t := i32) h2.q_next arrs.q_next ⋆ array (t := i32) h2.q_stamp arrs.q_stamp ⋆
            array (t := i32) h2.wsort arrs.wsort ⋆ array (t := i32) h2.work_stk1 ws1 ⋆
            array (t := i32) h2.scratch_buf arrs.scratch_buf ⋆ R,
          hbv_ok, hP_bv, by framecalc,
          fun scinc3 hp3 ps3 sc3 m3 hhp3 hps3 hsc3 hm3' => ?_⟩
        have hfr23 := bumpHdrFrame_set_scinc h2 scinc3
        simp only [wp]
        exact hJk1 m3 ⟨h2.set_scinc scinc3, hp3, ps3, sc3, BumpHdrFrame.trans hfr12 hfr23,
          hmcl2, hhp3.trans hhp2, hps3.trans hps2, hsc3.trans hsc2, by framecalc⟩
    · ftactic =>
        dsimp only [VsidsRem] at hm2
        exact ⟨h2, hp2, ps2, sc2, hfr12, hmcl2, hhp2, hps2, hsc2, by unfold BumpMem; framecalc⟩

private theorem bump_analyzed_vsids_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P_p2 : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {P_bv : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop}
    {P_dec : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop}
    {allow_reasons : Bool} {hp cnt : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {h1 : FullHdr} {ext1 : List (BitVec 64)}
    {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Jret : Post []} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hP2_step : ∀ {hp0 : BitVec 64} {ha hb : FullHdr} {Ra : Mem 64 → Prop},
      BumpHdrFrame ha hb → hb.min_clr_len = ha.min_clr_len → P_p2 hp0 ha Ra → P_p2 hp0 hb Ra)
    (hP_bv : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_bv hp0 h0 arrs0.heap arrs0.pos arrs0.score (BumpBvRem hp0 h0 ext0 arrs0 R0))
    (hP_dec : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_dec hp0 h0 arrs0.score (BumpDecayRem hp0 h0 ext0 arrs0 R0))
    (hBumpVar : Γ.Has "kissat_bump_variable" (BumpVariableSpecWith P_bv))
    (hDecay : Γ.Has "kissat_bump_score_increment" (BumpScoreCallSpecWith P_dec))
    (hl0 : BumpLengthsOk h arrs)
    (hp1 : BumpPhase1PostW W2b allow_reasons hp h ext arrs h1 ext1 mrk1 ws1)
    (hP2 : P_p2 hp h1 R)
    (hcnt : cnt = h1.min_clr_len)
    (hm1 : (BumpMem hp h1 ext1 { arrs with mark := mrk1, work_stk1 := ws1 } ⋆ R) m1)
    (hQ : ∀ h' ext' arrs' m', BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' →
      (BumpMem hp h' ext' arrs' ⋆ R) m' → Q () m')
    (hJret : ∀ m_end, Q () m_end → Jret () m_end) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js_1 => .cons (fun p =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (.var p.fst, .var cnt, ()) } fun p_1 =>
        .jnz (.var p_1.fst)
          (.let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.fst, .imm 4, ()) } fun p_2 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var h.work_stk1, .var p_2.fst, ()) } fun p_3 =>
           .load i32 (.var p_3.fst) fun ld =>
           .group (sig := [[]]) (fun _Js => .cons (fun _ =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p.fst, .imm 1, ()) } fun p =>
             .jump Js_1.fst (.var p.fst, ())) .nil) fun Js =>
           .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
           .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                   args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
           .jnz (.var p.fst)
             (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
              .let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var p.fst, .imm 4, ()) } fun p =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var h.flags, .var p.fst, ()) } fun p =>
              .load i32 (.var p.fst) fun ld_2 =>
              .let_ { sig := [i32, i32], code := .and i32,
                      args := (.var ld_2, .imm 1, ()) } fun p =>
              .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                      args := (.var p.fst, .imm 0, ()) } fun p =>
              .jnz (.var p.fst)
                (.call (as := [i64, i32]) (bs := []) "kissat_bump_variable"
                   (.var hp, .var ld, ()) fun _ => .jump Js.fst ())
                (.jump Js.fst ()))
             (.jump Js.fst ()))
          (.call (as := [i64]) (bs := []) "kissat_bump_score_increment"
             (.var hp, ()) fun _ => .jump (Jret, ()).fst ()))
        .nil) fun Js => .jump Js.fst (.imm 0, ())) m1 := by
  subst hcnt
  have hcv1 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hp1.hdr.core
  have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hp1.hdr.cfg
  have hcv_le := hl0.cur_vars_le
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 := by
    have := hl0.max_vars_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
  have hfl_p : h1.flags = h.flags := congrArg FullHdrCfg.flags hp1.hdr.cfg
  have hws1_p : h1.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hp1.hdr.cfg
  have hhp_p : h1.heap = h.heap := congrArg FullHdrCfg.heap hp1.hdr.cfg
  have hpos_p : h1.pos = h.pos := congrArg FullHdrCfg.pos hp1.hdr.cfg
  have hsco_p : h1.score = h.score := congrArg FullHdrCfg.score hp1.hdr.cfg
  have hws1_lt : ws1.length < 2 ^ 62 := by
    rw [hp1.ws1_len]; have := hl0.max_vars_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
  have hfl_lt : arrs.flags.length < 2 ^ 62 := by
    rw [hl0.flags_len]; have := hl0.max_vars_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) m2 => ∃ (h2 : FullHdr) (hp2 ps2 : List (BitVec 32))
      (sc2 : List (BitVec 64)),
      BumpHdrFrame h1 h2 ∧ h2.min_clr_len = h1.min_clr_len ∧
      k.toNat ≤ h1.min_clr_len.toNat ∧
      hp2.length = arrs.heap.length ∧ ps2.length = arrs.pos.length ∧
      sc2.length = arrs.score.length ∧
      (BumpMem hp h2 ext1 { arrs with
        mark := mrk1, heap := hp2, pos := ps2, work_stk1 := ws1, score := sc2 } ⋆ R) m2)
    (fun (k, ()) _ => h1.min_clr_len.toNat - k.toNat)
    (fun Jk hJk => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨h1, arrs.heap, arrs.pos, arrs.score, BumpHdrFrame.refl h1, rfl,
            Nat.zero_le _, rfl, rfl, rfl, hm1⟩)
    (fun Jk (k, ()) m2 ⟨h2, hp2, ps2, sc2, hfr12, hmcl2, hk_le, hhp2, hps2, hsc2, hm2⟩ ihk => ?_)
  rw [Blocks.get_here]; dsimp only
  have hcv21 : h2.cur_vars = h1.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr12.core
  have hfl2_p : h2.flags = h.flags := (congrArg FullHdrCfg.flags hfr12.cfg).trans hfl_p
  have hws12_p : h2.work_stk1 = h.work_stk1 :=
    (congrArg FullHdrCfg.work_stk1 hfr12.cfg).trans hws1_p
  have hmcl_ws1 : h1.min_clr_len.toNat ≤ ws1.length := by
    rw [hp1.ws1_len]; have := hp1.mcl_le; rw [hcv1] at this; omega
  rw [← hws12_p]
  have hrem : (array (t := i32) h2.work_stk1 ws1 ⋆ (array (t := i32) h2.flags arrs.flags ⋆
      VsidsRem hp h2 ext1 arrs mrk1 hp2 ps2 sc2 R)) m2 := by
    dsimp only [VsidsRem]; unfold BumpMem at hm2; framecalc
  clear hm2
  have hmv21 : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hfr12.cfg
  have hmcl_le2 : h2.min_clr_len.toNat ≤ h2.max_vars.toNat := by
    have := hl0.cur_vars_le; rw [hmcl2, hmv21, hmv1]
    have := hp1.mcl_le; rw [hcv1] at this; omega
  have h02 := BumpHdrFrame.trans hp1.hdr hfr12
  have hmv20 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars h02.cfg
  have hl2 : BumpLengthsOk h2 { arrs with
      mark := mrk1, heap := hp2, pos := ps2, work_stk1 := ws1, score := sc2 } :=
    { bumpLengthsOk_congr_hdr hl0 h02 hmcl_le2 with
      mark_len := by rw [hmv20]; exact hp1.mrk_len
      heap_len_arr := by rw [hmv20, hhp2]; exact hl0.heap_len_arr
      pos_len := by rw [hmv20, hps2]; exact hl0.pos_len
      work_stk1_len := by rw [hmv20]; exact hp1.ws1_len
      score_len := by rw [hmv20, hsc2]; exact hl0.score_len }
  have hP2_cur := hP2_step hfr12 hmcl2 hP2
  refine ws_loop_step_wp hws1_lt (fun hk => by omega) hrem (fun hk_lt hk_ws1 _ => ?_)
    (fun _hge => ?_)
  · have hbv_cv : (ws1[k.toNat]'hk_ws1).toNat < h2.cur_vars.toNat := by
      rw [hcv21]
      have h1' := hp1.ws1_cov k.toNat hk_lt
      rwa [List.getElem?_eq_getElem hk_ws1, Option.getD_some] at h1'
    have hbv4 : ((ws1[k.toNat]'hk_ws1).setWidth 64 * 4#64).toNat / 4 =
        (ws1[k.toNat]'hk_ws1).toNat := by
      rw [BitVec.toNat_mul, bv32_setWidth64_toNat]
      have := (ws1[k.toNat]'hk_ws1).isLt; bv_omega
    have hbv_fl : (ws1[k.toNat]'hk_ws1).toNat < arrs.flags.length := by
      rw [hl0.flags_len]; rw [hcv21, hcv1] at hbv_cv; omega
    refine wp_join_group (ts := [])
      (fun _ m3 => ∃ (h3 : FullHdr) (hp3 ps3 : List (BitVec 32)) (sc3 : List (BitVec 64)),
        BumpHdrFrame h1 h3 ∧ h3.min_clr_len = h1.min_clr_len ∧
        hp3.length = arrs.heap.length ∧ ps3.length = arrs.pos.length ∧
        sc3.length = arrs.score.length ∧
        (BumpMem hp h3 ext1 { arrs with
          mark := mrk1, heap := hp3, pos := ps3, work_stk1 := ws1, score := sc3 } ⋆ R) m3) ?_ ?_
    · intro _ _ m3 ⟨h3, hp3, ps3, sc3, hfr13, hmcl3, hhp3, hps3, hsc3, hm3⟩
      rw [Blocks.get_here]
      exact loop_inc_jump_wp (ihk (k + 1#64, ()) m3 (by bv_omega)
        ⟨h3, hp3, ps3, sc3, hfr13, hmcl3, by bv_omega, hhp3, hps3, hsc3, hm3⟩)
    · intro Jk1 hJk1
      exact bump_analyzed_vsids_step_wp (arrs := arrs) hBumpVar
        (hP_bv hp h2 ext1 { arrs with
            mark := mrk1, heap := hp2, pos := ps2, work_stk1 := ws1, score := sc2 }
          R hl2 hp1.m6 hP2_cur)
        hl0 hfr12 hmcl2 hcv1 hfl_p hhp2 hps2 hsc2 hbv_cv hbv_fl hbv4 hfl_lt hrem
        (fun m3 h3 => hJk1 () m3 h3)
  · dsimp only [VsidsRem] at hrem
    have hm2 : (BumpMem hp h2 ext1 { arrs with
        mark := mrk1, heap := hp2, pos := ps2, work_stk1 := ws1, score := sc2 } ⋆ R) m2 := by
      unfold BumpMem; framecalc
    clear hrem
    have hmv29 := hl0.max_vars_lt
    have hsc_ok : ScoreOk h2 sc2 :=
      { cur_vars_le := by rw [hcv21, hcv1, hsc2, hl0.score_len]; exact hcv_le
        sc_lt := by rw [hsc2, hl0.score_len]; exact Nat.lt_trans hmv29 (by decide) }
    have hPd := hP_dec hp h2 ext1 _ R hl2 hp1.m6 hP2_cur
    dsimp only [BumpDecayRem] at hPd
    sym =>
      fsteps_nogrp
      ftactic =>
        c0_hcall hDecay
        refine ⟨h2, sc2,
          array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h2.values arrs.values ⋆
            array (t := i8) h2.mark mrk1 ⋆ array (t := i32) h2.flags arrs.flags ⋆
            array (t := i32) h2.level arrs.level ⋆ array (t := i32) h2.reason arrs.reason ⋆
            array (t := i32) h2.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h2.repr arrs.repr ⋆
            array (t := i32) h2.arena arrs.arena ⋆ array (t := i32) h2.heap hp2 ⋆
            array (t := i32) h2.pos ps2 ⋆ array (t := i32) h2.q_prev arrs.q_prev ⋆
            array (t := i32) h2.q_next arrs.q_next ⋆ array (t := i32) h2.q_stamp arrs.q_stamp ⋆
            array (t := i32) h2.wsort arrs.wsort ⋆ array (t := i32) h2.work_stk1 ws1 ⋆
            array (t := i32) h2.scratch_buf arrs.scratch_buf ⋆ R,
          hsc_ok, hPd, by framecalc, fun scinc3 sc3 m3 hsc3 hm3' => ?_⟩
        have hfr23 := bumpHdrFrame_set_scinc h2 scinc3
        simp only [wp]
        exact hJret m3 (hQ (h2.set_scinc scinc3) ext1
          { arrs with
            mark := mrk1, heap := hp2, pos := ps2, work_stk1 := ws1, score := sc3 }
          m3 (bumpAnalyzedPostW_of_vsids hl0 hp1 (BumpHdrFrame.trans hfr12 hfr23)
            hmcl2 hhp2 hps2 (hsc3.trans hsc2)) (by framecalc))

private theorem bump_analyzed_phase2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P_p2 : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {P_sort : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop}
    {P_mtf : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop}
    {P_bv : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop}
    {P_dec : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop}
    {allow_reasons : Bool} {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {h1 : FullHdr} {ext1 : List (BitVec 64)}
    {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hP2_step : ∀ {hp0 : BitVec 64} {ha hb : FullHdr} {Ra : Mem 64 → Prop},
      BumpHdrFrame ha hb → hb.min_clr_len = ha.min_clr_len → P_p2 hp0 ha Ra → P_p2 hp0 hb Ra)
    (hP_sort : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_sort hp0 h0 arrs0.q_stamp arrs0.work_stk1 arrs0.repr arrs0.wsort arrs0.scratch_buf
        (BumpSortRem hp0 h0 ext0 arrs0 R0))
    (hP_mtf : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_mtf hp0 h0 arrs0.q_prev arrs0.q_next arrs0.q_stamp arrs0.values
        (BumpMtfRem hp0 h0 ext0 arrs0 R0))
    (hP_bv : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_bv hp0 h0 arrs0.heap arrs0.pos arrs0.score (BumpBvRem hp0 h0 ext0 arrs0 R0))
    (hP_dec : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_dec hp0 h0 arrs0.score (BumpDecayRem hp0 h0 ext0 arrs0 R0))
    (hSort : Γ.Has "kissat_sort_bump_queue" (SortBumpQueueSpecWith P_sort))
    (hMtf : Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith P_mtf))
    (hBumpVar : Γ.Has "kissat_bump_variable" (BumpVariableSpecWith P_bv))
    (hDecay : Γ.Has "kissat_bump_score_increment" (BumpScoreCallSpecWith P_dec))
    (hl0 : BumpLengthsOk h arrs)
    (hp1 : BumpPhase1PostW W2b allow_reasons hp h ext arrs h1 ext1 mrk1 ws1)
    (hP2 : P_p2 hp h1 R)
    (hm1 : (BumpMem hp h1 ext1 { arrs with mark := mrk1, work_stk1 := ws1 } ⋆ R) m1)
    (hQ : ∀ h' ext' arrs' m', BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' →
      (BumpMem hp h' ext' arrs' ⋆ R) m' → Q () m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var hp, .imm 272, ()) } fun p =>
       .load i64 (.var p.fst) fun ld =>
       .group (sig := [[]]) (fun _Js => .cons (fun _ => .ret ()) .nil) fun Js =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var hp, .imm 552, ()) } fun p =>
       .load i64 (.var p.fst) fun ld_1 =>
       .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
               args := (.var ld_1, .imm 0, ()) } fun p =>
       .jnz (.var p.fst)
         (.group (sig := [[]]) (fun _Js_1 => .cons (fun _ =>
           .group (sig := [[i64]]) (fun Js_2 => .cons (fun p =>
             .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                     args := (.var p.fst, .var ld, ()) } fun p_1 =>
             .jnz (.var p_1.fst)
               (.let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.fst, .imm 4, ()) } fun p_2 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var h.work_stk1, .var p_2.fst, ()) } fun p_3 =>
                .load i32 (.var p_3.fst) fun ld =>
                .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var p.fst, .imm 1, ()) } fun p =>
                  .jump Js_2.fst (.var p.fst, ())) .nil) fun Js =>
                .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                        args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
                .jnz (.var p.fst)
                  (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                   .let_ { sig := [i64, i64], code := .mul i64,
                           args := (.var p.fst, .imm 4, ()) } fun p =>
                   .let_ { sig := [i64, i64], code := .add i64,
                           args := (.var h.flags, .var p.fst, ()) } fun p =>
                   .load i32 (.var p.fst) fun ld_2 =>
                   .let_ { sig := [i32, i32], code := .and i32,
                           args := (.var ld_2, .imm 1, ()) } fun p =>
                   .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                           args := (.var p.fst, .imm 0, ()) } fun p =>
                   .jnz (.var p.fst)
                     (.call (as := [i64, i32]) (bs := []) "kissat_move_to_front"
                        (.var hp, .var ld, ()) fun _ => .jump Js.fst ())
                     (.jump Js.fst ()))
                  (.jump Js.fst ()))
               (.jump Js.fst ())) .nil)
             fun Js => .jump Js.fst (.imm 0, ())) .nil)
           fun Js =>
           .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                   args := (.var ld, .var h.cur_vars, ()) } fun p =>
           .jnz (.var p.fst)
             (.call (as := [i64, i64]) (bs := []) "kissat_sort_bump_queue"
                (.var hp, .var ld, ()) fun _ => .jump Js.fst ())
             (.jump Js.fst ()))
         (.group (sig := [[i64]]) (fun Js_1 => .cons (fun p =>
           .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                   args := (.var p.fst, .var ld, ()) } fun p_1 =>
           .jnz (.var p_1.fst)
             (.let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var p.fst, .imm 4, ()) } fun p_2 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var h.work_stk1, .var p_2.fst, ()) } fun p_3 =>
              .load i32 (.var p_3.fst) fun ld =>
              .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var p.fst, .imm 1, ()) } fun p =>
                .jump Js_1.fst (.var p.fst, ())) .nil) fun Js =>
              .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
              .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                      args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
              .jnz (.var p.fst)
                (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                 .let_ { sig := [i64, i64], code := .mul i64,
                         args := (.var p.fst, .imm 4, ()) } fun p =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var h.flags, .var p.fst, ()) } fun p =>
                 .load i32 (.var p.fst) fun ld_2 =>
                 .let_ { sig := [i32, i32], code := .and i32,
                         args := (.var ld_2, .imm 1, ()) } fun p =>
                 .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                         args := (.var p.fst, .imm 0, ()) } fun p =>
                 .jnz (.var p.fst)
                   (.call (as := [i64, i32]) (bs := []) "kissat_bump_variable"
                      (.var hp, .var ld, ()) fun _ => .jump Js.fst ())
                   (.jump Js.fst ()))
                (.jump Js.fst ()))
             (.call (as := [i64]) (bs := []) "kissat_bump_score_increment"
                (.var hp, ()) fun _ => .jump Js.fst ()))
           .nil) fun Js => .jump Js.fst (.imm 0, ()))) m1 := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m_end => Q () m_end)
        (fun _ _ m_end hq => hq) (fun Jret hJret => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact bump_analyzed_mtf_wp (P_p2 := P_p2) hP2_step hP_sort hP_mtf hSort hMtf hl0 hp1 hP2
              rfl hm1 hQ (fun m => hJret () m)
        · ftactic =>
            exact bump_analyzed_vsids_wp (P_p2 := P_p2) hP2_step hP_bv hP_dec hBumpVar hDecay hl0
              hp1 hP2 rfl hm1 hQ (fun m => hJret () m)

private theorem bumpPhase1BridgeW_self {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_refl : ∀ ext, W2b ext ext) (allow_reasons : Bool) {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs} {R : Mem 64 → Prop}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) :
    BumpPhase1BridgeW W2b allow_reasons hp h ext arrs R h ext arrs R :=
  { hdr := BumpHdrFrame.refl h
    m6 := hpre.m6
    ext_w2a := m6ExtW2aRelW_refl hW2b_refl ext
    values_eq := rfl
    flags_eq := rfl
    level_eq := rfl
    reason_eq := rfl
    tmp_lits_eq := rfl
    arena_eq := rfl
    cov_pres := id
    no_reasons := fun _ => ⟨rfl, rfl, rfl, rfl⟩ }

private theorem bumpAnalyzedPostW_self {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_refl : ∀ ext, W2b ext ext) (allow_reasons : Bool) {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) :
    BumpAnalyzedPostW W2b allow_reasons hp h h ext ext arrs arrs :=
  { hdr := BumpHdrFrame.refl h
    m6 := hpre.m6
    ext_w2a := m6ExtW2aRelW_refl hW2b_refl ext
    lengths := hpre.lengths
    values_eq := rfl
    flags_eq := rfl
    level_eq := rfl
    reason_eq := rfl
    tmp_lits_eq := rfl
    arena_eq := rfl
    cov_pres := id
    no_reasons := fun harf => ⟨rfl, rfl, rfl, fun k hk => by
      have hc : h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
          ∀ k < h.min_clr_len.toNat,
            (arrs.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat := by
        have hm := hpre.mode; simp only [BumpAnalyzedModePre, harf] at hm; exact hm
      exact hc.2 k hk⟩ }

private theorem tiersCall_of_delaying {Γ : Env} {R0 : Mem 64 → Prop}
    (hDel : Γ.Has "kissat_delaying" delayingSpec) :
    Γ.Has "kissat_delaying" (BumpTiersCallSpec [i64] [.bool] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hDel (hp, id, ()) m Q X ⟨h, ext, array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R,
    hm6, by unfold BumpMem at hm; framecalc, fun res ext' m' hm6' hw' hm' => ?_⟩
  exact hQ (res, ()) h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6', hw', hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by unfold BumpMem; framecalc)

private theorem tiersCall_of_drAllow {Γ : Env} {R0 : Mem 64 → Prop}
    (hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec) :
    Γ.Has "kissat_decision_rate_allow"
      (BumpTiersCallSpec [] [.bool] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hDr (hp, ()) m Q X ⟨h, ext, array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R,
    hm6, by unfold BumpMem at hm; framecalc, fun res ext' m' hm6' _ hext' hm' => ?_⟩
  exact hQ (res, ()) h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6',
      fun hi => ⟨hext' hi ▸ hi, hext' hi ▸ (m6ExtW2aRel_refl ext hi).2⟩,
      hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by unfold BumpMem; framecalc)

private theorem tiersCall_of_bumpDelay {Γ : Env} {R0 : Mem 64 → Prop}
    (hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec) :
    Γ.Has "kissat_bump_delay" (BumpTiersCallSpec [i64] [] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hBumpD (hp, id, ()) m Q X ⟨h, ext, array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R,
    hm6, by unfold BumpMem at hm; framecalc, fun ext' m' hm6' hw' hm' => ?_⟩
  exact hQ () h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6', hw', hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by unfold BumpMem; framecalc)

private theorem tiersCall_of_reduceDelay {Γ : Env} {R0 : Mem 64 → Prop}
    (hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec) :
    Γ.Has "kissat_reduce_delay" (BumpTiersCallSpec [i64] [] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hRedD (hp, id, ()) m Q X ⟨h, ext, array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R,
    hm6, by unfold BumpMem at hm; framecalc, fun ext' m' hm6' hw' hm' => ?_⟩
  exact hQ () h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6', hw', hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by unfold BumpMem; framecalc)

/-- Framed WP soundness proof for `kissat_bump_analyzed`, parameterized over `W2b`, caller `P` on
`Tiers`, and Phase-2 bump calls so `Proof.Bump.Shim` can adapt legacy `FullMem`/`FullM6HdrMem`. -/
public theorem kissat_bump_analyzed_wp_framed (Γ : Env)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (hW2b_refl : ∀ ext, W2b ext ext)
    (hW2b_trans : ∀ {e1 e2 e3}, W2b e1 e2 → W2b e2 e3 → W2b e1 e3)
    (P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop)
    (P_p2 : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (P_sort : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop)
    (P_mtf : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop)
    (P_bv : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop)
    (P_dec : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hP_upd : ∀ {hp : BitVec 64} {h h1 : FullHdr} {arrs : BumpArrs} {R : Mem 64 → Prop}
      {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)},
      BumpLengthsOk h arrs → P hp h arrs R → BumpHdrFrame h h1 →
      h1.min_clr_len.toNat ≤ h.cur_vars.toNat → mrk1.length = h.max_vars.toNat →
      ws1.length = 2 * h.max_vars.toNat → P hp h1 { arrs with mark := mrk1, work_stk1 := ws1 } R)
    (hP_p2 : ∀ {hp : BitVec 64} {h1 : FullHdr} {arrs1 : BumpArrs} {R1 : Mem 64 → Prop},
      BumpLengthsOk h1 arrs1 → P hp h1 arrs1 R1 → P_p2 hp h1 R1)
    (hP2_step : ∀ {hp0 : BitVec 64} {ha hb : FullHdr} {Ra : Mem 64 → Prop},
      BumpHdrFrame ha hb → hb.min_clr_len = ha.min_clr_len → P_p2 hp0 ha Ra → P_p2 hp0 hb Ra)
    (hP_sort : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_sort hp0 h0 arrs0.q_stamp arrs0.work_stk1 arrs0.repr arrs0.wsort arrs0.scratch_buf
        (BumpSortRem hp0 h0 ext0 arrs0 R0))
    (hP_mtf : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_mtf hp0 h0 arrs0.q_prev arrs0.q_next arrs0.q_stamp arrs0.values
        (BumpMtfRem hp0 h0 ext0 arrs0 R0))
    (hP_bv : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_bv hp0 h0 arrs0.heap arrs0.pos arrs0.score (BumpBvRem hp0 h0 ext0 arrs0 R0))
    (hP_dec : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_dec hp0 h0 arrs0.score (BumpDecayRem hp0 h0 ext0 arrs0 R0))
    (hDel : Γ.Has "kissat_delaying" (BumpTiersCallSpecW W2b [i64] [.bool] P))
    (hDr : Γ.Has "kissat_decision_rate_allow" (BumpTiersCallSpecW W2b [] [.bool] P))
    (hBumpD : Γ.Has "kissat_bump_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hRedD : Γ.Has "kissat_reduce_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hSort : Γ.Has "kissat_sort_bump_queue" (SortBumpQueueSpecWith P_sort))
    (hMtf : Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith P_mtf))
    (hBumpVar : Γ.Has "kissat_bump_variable" (BumpVariableSpecWith P_bv))
    (hDecay : Γ.Has "kissat_bump_score_increment" (BumpScoreCallSpecWith P_dec))
    {hp : BitVec 64} {allow_reasons : Bool} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) (hP : P hp h arrs R)
    (hm : (BumpMem hp h ext arrs ⋆ R) m)
    (hQ : ∀ (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs) (R1 : Mem 64 → Prop)
      (h' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs) (m' : Mem 64),
      P hp h1 arrs1 R1 →
      BumpAnalyzedPostW W2b allow_reasons hp h1 h' ext1 ext' arrs1 arrs' →
      BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' →
      (BumpMem hp h' ext' arrs' ⋆ R1) m' → Q () m') :
    Func.wp Γ kissat_bump_analyzed_body (hp, allow_reasons, ()) m Q X := by
  have hl0 := hpre.lengths
  have hm60 := hpre.m6
  have hmv_lt := hl0.max_vars_lt
  have hac_lt := hl0.arena_cap_lt
  have hsc_lt := hl0.scratch_cap_lt
  have hcv_le := hl0.cur_vars_le
  have hal_le := hl0.arena_len_le
  have htl_le := hl0.tmp_len_le
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 := by
    have : dimacsBound = 2 ^ 28 := rfl; omega
  have hal_lt32 : h.arena_len.toNat < 2 ^ 32 := by
    have : dimacsBound = 2 ^ 28 := rfl; omega
  unfold Func.wp kissat_bump_analyzed_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hps := bumpAnalyzedPostW_self hW2b_refl allow_reasons hpre
        exact hQ h ext arrs R h ext arrs m hP hps hps hm
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun _ m1 => ∃ (h1 : FullHdr) (ext1 : List (BitVec 64))
            (arrs1 : BumpArrs) (R1 : Mem 64 → Prop),
            BumpPhase1BridgeW W2b allow_reasons hp h ext arrs R h1 ext1 arrs1 R1 ∧
            BumpAnalyzedPre allow_reasons hp h1 ext1 arrs1 ∧ P hp h1 arrs1 R1 ∧
            (BumpMem hp h1 ext1 arrs1 ⋆ R1) m1) ?_ ?_
        · intro _ _ m1 ⟨h1, ext1, arrs1, R1, hbr1, hpre1, hP1, hm1⟩
          rw [Blocks.get_here]; dsimp only
          have hm1' : (BumpMem hp h1 ext1
              { arrs1 with mark := arrs1.mark, work_stk1 := arrs1.work_stk1 } ⋆ R1) m1 := by
            have heq : { arrs1 with mark := arrs1.mark, work_stk1 := arrs1.work_stk1 } = arrs1 := by
              cases arrs1; rfl
            rwa [heq]
          have hfl1 : h.flags = h1.flags := (congrArg FullHdrCfg.flags hbr1.hdr.cfg).symm
          have hws11 : h.work_stk1 = h1.work_stk1 :=
            (congrArg FullHdrCfg.work_stk1 hbr1.hdr.cfg).symm
          have hcv11 : h.cur_vars = h1.cur_vars :=
            (congrArg BumpCoreHdrExceptMcl.cur_vars hbr1.hdr.core).symm
          simp only [hfl1, hws11, hcv11]
          exact bump_analyzed_phase2_wp (P_p2 := P_p2) hP2_step hP_sort hP_mtf hP_bv hP_dec
            hSort hMtf hBumpVar hDecay hpre1.lengths
            (bumpPhase1PostW_self hW2b_refl allow_reasons hpre1) (hP_p2 hpre1.lengths hP1) hm1'
            (fun h' ext' arrs' m' hp2 hm' =>
              hQ h1 ext1 arrs1 R1 h' ext' arrs' m' hP1 hp2
                (@bumpAnalyzedPostW_comp_bridge W2b (fun {_ _ _} => hW2b_trans)
                  allow_reasons hp h h1 h' ext ext1 ext' arrs arrs1 arrs' R R1 hbr1 hp2) hm')
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                c0_hcall hDel
                refine ⟨h, ext, arrs, R, hm60, hl0, hP, hm,
                  fun _del h1 ext1 arrs1 R1 m1 hs1 hm1' => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have har : allow_reasons = true := by assumption
                      have hcov0 : BumpMarksCov h arrs.mark arrs.work_stk1 := by
                        have hm0 := hpre.mode; simp only [BumpAnalyzedModePre, har] at hm0
                        exact hm0
                      have hcov1 := bumpMarksCov_congr_hdr
                        (congrArg BumpCoreHdrExceptMcl.cur_vars hs1.hdr.core)
                        (congrArg FullHdrCfg.max_vars hs1.hdr.cfg) hs1.mcl
                        (hs1.mark_eq.symm ▸ hs1.work_stk1_eq.symm ▸ hcov0)
                      have hpre1 : BumpAnalyzedPre allow_reasons hp h1 ext1 arrs1 :=
                        ⟨hs1.m6, hs1.lengths, by simp only [BumpAnalyzedModePre, har]; exact hcov1⟩
                      refine ⟨h1, ext1, arrs1, R1,
                        { hdr := hs1.hdr, m6 := hs1.m6, ext_w2a := hs1.ext_w2a,
                          values_eq := hs1.values_eq, flags_eq := hs1.flags_eq,
                          level_eq := hs1.level_eq, reason_eq := hs1.reason_eq,
                          tmp_lits_eq := hs1.tmp_lits_eq, arena_eq := hs1.arena_eq,
                          cov_pres := fun _ => hcov1,
                          no_reasons := fun hf => Bool.noConfusion (hf.symm.trans har) },
                        hpre1, hs1.ok, hm1'⟩
                  · ftactic =>
                      have har : allow_reasons = true := by assumption
                      c0_hcall hDr
                      refine ⟨h1, ext1, arrs1, R1, hs1.m6, hs1.lengths, hs1.ok, hm1',
                        fun _dr h2 ext2 arrs2 R2 m2 hs2 hm2' => ?_⟩
                      have h02 := BumpHdrFrame.trans hs1.hdr hs2.hdr
                      have hw02 := @m6ExtW2aRelW_trans W2b (fun {_ _ _} => hW2b_trans) _ _ _
                        hs1.ext_w2a hs2.ext_w2a
                      have hva02 := hs2.values_eq.trans hs1.values_eq
                      have hfl02 := hs2.flags_eq.trans hs1.flags_eq
                      have hlv02 := hs2.level_eq.trans hs1.level_eq
                      have hrs02 := hs2.reason_eq.trans hs1.reason_eq
                      have htp02 := hs2.tmp_lits_eq.trans hs1.tmp_lits_eq
                      have har02 := hs2.arena_eq.trans hs1.arena_eq
                      have hcov0 : BumpMarksCov h arrs.mark arrs.work_stk1 := by
                        have hm0 := hpre.mode; simp only [BumpAnalyzedModePre, har] at hm0
                        exact hm0
                      have hcov1 := bumpMarksCov_congr_hdr
                        (congrArg BumpCoreHdrExceptMcl.cur_vars hs1.hdr.core)
                        (congrArg FullHdrCfg.max_vars hs1.hdr.cfg) hs1.mcl
                        (hs1.mark_eq.symm ▸ hs1.work_stk1_eq.symm ▸ hcov0)
                      have hcov2 := bumpMarksCov_congr_hdr
                        (congrArg BumpCoreHdrExceptMcl.cur_vars hs2.hdr.core)
                        (congrArg FullHdrCfg.max_vars hs2.hdr.cfg) hs2.mcl
                        (hs2.mark_eq.symm ▸ hs2.work_stk1_eq.symm ▸ hcov1)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have har : allow_reasons = true := by assumption
                            have hmcl02 : h.min_clr_len = h2.min_clr_len :=
                              (hs2.mcl.trans hs1.mcl).symm
                            have hcv02 : h.cur_vars = h2.cur_vars :=
                              (congrArg BumpCoreHdrExceptMcl.cur_vars h02.core).symm
                            have hws02 : h.work_stk1 = h2.work_stk1 :=
                              (congrArg FullHdrCfg.work_stk1 h02.cfg).symm
                            have hmk02 : h.mark = h2.mark := (congrArg FullHdrCfg.mark h02.cfg).symm
                            have hlv02' : h.level = h2.level :=
                              (congrArg FullHdrCfg.level h02.cfg).symm
                            have hrs02' : h.reason = h2.reason :=
                              (congrArg FullHdrCfg.reason h02.cfg).symm
                            have htlp02 : h.tmp_lits = h2.tmp_lits :=
                              (congrArg FullHdrCfg.tmp_lits h02.cfg).symm
                            have har02' : h.arena = h2.arena :=
                              (congrArg FullHdrCfg.arena h02.cfg).symm
                            simp only [hmcl02, hcv02, hws02, hmk02, hlv02', hrs02',
                              htlp02, har02']
                            exact bump_analyzed_reason_loop_wp hBumpD hRedD hs2.lengths hs2.m6
                              hcov2
                              (fun hfr_k hmcl_k hmrk_k hws_k =>
                                hP_upd hs2.lengths hs2.ok hfr_k hmcl_k hmrk_k hws_k)
                              hm2'
                              (fun h3 ext3 arrs3 R3 m3 hfr3 hm63 hext3 hl3 hva3 hfl3 hlv3 hrs3
                                htp3 har3 hcov3 hP3 hm3 =>
                                hJs () m3 ⟨h3, ext3, arrs3, R3,
                                  { hdr := BumpHdrFrame.trans h02 hfr3
                                    m6 := hm63
                                    ext_w2a := @m6ExtW2aRelW_trans W2b (fun {_ _ _} => hW2b_trans)
                                      _ _ _ hw02 hext3
                                    values_eq := hva3.trans hva02
                                    flags_eq := hfl3.trans hfl02
                                    level_eq := hlv3.trans hlv02
                                    reason_eq := hrs3.trans hrs02
                                    tmp_lits_eq := htp3.trans htp02
                                    arena_eq := har3.trans har02
                                    cov_pres := fun _ => hcov3
                                    no_reasons := fun hf =>
                                      Bool.noConfusion (hf.symm.trans har) },
                                  ⟨hm63, hl3, by simp only [BumpAnalyzedModePre, har]; exact hcov3⟩,
                                  hP3, hm3⟩)
                        · ftactic =>
                            have hpre2 : BumpAnalyzedPre allow_reasons hp h2 ext2 arrs2 :=
                              ⟨hs2.m6, hs2.lengths,
                                by simp only [BumpAnalyzedModePre, har]; exact hcov2⟩
                            exact ⟨h2, ext2, arrs2, R2,
                              { hdr := h02, m6 := hs2.m6, ext_w2a := hw02,
                                values_eq := hva02, flags_eq := hfl02, level_eq := hlv02,
                                reason_eq := hrs02, tmp_lits_eq := htp02, arena_eq := har02,
                                cov_pres := fun _ => hcov2,
                                no_reasons := fun hf => Bool.noConfusion (hf.symm.trans har) },
                              hpre2, hs2.ok, hm2'⟩
            · ftactic =>
                exact ⟨h, ext, arrs, R, bumpPhase1BridgeW_self hW2b_refl allow_reasons hpre,
                  hpre, hP, hm⟩

/-- WP soundness proof for `kissat_bump_analyzed` against `bumpAnalyzedSpec`. -/
public theorem kissat_bump_analyzed_wp (Γ : Env)
    (hDel : Γ.Has "kissat_delaying" delayingSpec)
    (hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec)
    (hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec)
    (hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec)
    (hSort : Γ.Has "kissat_sort_bump_queue" sortBumpQueueSpec)
    (hMtf : Γ.Has "kissat_move_to_front" moveToFrontSpec)
    (hBumpVar : Γ.Has "kissat_bump_variable" bumpVariableSpec)
    (hDecay : Γ.Has "kissat_bump_score_increment" bumpScoreIncrementSpec) :
    ∀ a m Q X, bumpAnalyzedSpec a m Q X →
      Func.wp Γ kissat_bump_analyzed_body a m Q X := by
  rintro ⟨hp, allow_reasons, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hpre, hm, hQ⟩
  exact kissat_bump_analyzed_wp_framed Γ M6ExtW2bPres (fun _ _ _ _ => rfl)
    (fun h12 h23 k h1 h8 => (h23 k h1 h8).trans (h12 k h1 h8))
    (fun _ _ _ R1 => R1 = R) (fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ hP _ _ _ _ => hP) (fun _ _ => trivial) (fun _ _ h => h)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (tiersCall_of_delaying hDel) (tiersCall_of_drAllow hDr)
    (tiersCall_of_bumpDelay hBumpD) (tiersCall_of_reduceDelay hRedD)
    (by
      rintro ⟨hp', n', ⟨⟩⟩ m0 Q0 X0 ⟨h0, qs0, ana0, rp0, ws0, sb0, R0, hpre0, _, hm0, hQ0⟩
      exact hSort (hp', n', ()) m0 Q0 X0 ⟨h0, qs0, ana0, rp0, ws0, sb0, R0, hpre0, hm0, hQ0⟩)
    (by
      rintro ⟨hp', v', ⟨⟩⟩ m0 Q0 X0 ⟨h0, qp0, qn0, qs0, vals0, R0, hok0, _, hm0, hQ0⟩
      exact hMtf (hp', v', ()) m0 Q0 X0 ⟨h0, qp0, qn0, qs0, vals0, R0, hok0, hm0, hQ0⟩)
    (by
      rintro ⟨hp', v', ⟨⟩⟩ m0 Q0 X0 ⟨h0, hp0, ps0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hBumpVar (hp', v', ()) m0 Q0 X0 ⟨h0, hp0, ps0, sc0, R0, hok0, hm0, hQ0⟩)
    (by
      rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0 ⟨h0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hDecay (hp', ()) m0 Q0 X0 ⟨h0, sc0, R0, hok0, hm0, hQ0⟩)
    hpre rfl hm
    (fun _ _ _ _ h' ext' arrs' m' hR1 _ hpost hm' => hQ h' ext' arrs' m' hpost (hR1 ▸ hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Bump
