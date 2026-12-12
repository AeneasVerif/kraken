/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_pick_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickHelpers
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# Tail & Branch WP Helpers for `kissat_walk_pick_literal`
(`Proofs.Walk.PickTailHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Src.Walk

c0_subexpr_slice! pickRngRndSub from kissat_walk_pick_literal_body at
  [to_jnz 7, jnzT, to_group, body 0, body 0, body 0, body 0, body 0, to_group, body 0, body 0,
    callSkip]
  cut [raw body at [to_group, body 0]]
private c0_subexpr_slice! pickRndGrpSub from pickRngRndSub at [to_store, storeSkip]
  cut [k at [to_group, body 0]]
c0_subexpr_slice! pickOkGrpSub from kissat_walk_pick_literal_body at
  [to_jnz 7, jnzT, to_group]
  cut [raw body at [body 0]]
c0_subexpr! pickOneLitSub from kissat_walk_pick_literal_body at
  [to_jnz 7, jnzT, to_group, body 0, body 0, body 0, body 0, entry, to_jnz, jnzF, to_jnz, jnzT]
c0_subexpr_slice! pickScoreGrpSub from kissat_walk_pick_literal_body at
  [to_jnz 7, jnzT, to_group, body 0, body 0, body 0, body 0, body 0, to_group]
  cut [raw body at [body 0]]
c0_subexpr! pickBinBothSub from kissat_walk_pick_literal_body at
  [to_jnz 7, jnzT, to_group, body 0, body 0, body 0, body 0, body 0]
c0_subexpr! pickLargeTailSub from kissat_walk_pick_literal_body at
  [to_jnz 10, jnzF, body 0, to_jnz 3, jnzF, to_group, body 0, to_group]
private c0_subexpr! pickClampPstepsSub from pickLargeTailSub at [body 0, body 0, body 0]
private c0_subexpr! pickClampPstepsRetSub from pickClampPstepsSub at [body 0]

private theorem pick_rnd_grp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (r__ : BitVec 64) {m : Mem 64} {body : Val i64 → Expr Val Cont [i64]}
    (hbody : ∀ rnd, wp Γ Q X (body rnd) m) :
    wp Γ Q X (pickRndGrpSub r__ body) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun _ m1 => m1 = m)
        (fun _ ⟨rnd, ⟨⟩⟩ m1 hm1 => by rw [hm1]; exact hbody rnd)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic =>
                sym =>
                  fsteps_nogrp
                  fcall! hFrom
                  fsteps_nogrp
                  ftactic => rfl)

public theorem pick_rng_rnd_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)}
    {m : Mem 64} {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hscr_len : scr.length = vs.scratch_buf.length)
    (hcap : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hbody : ∀ rnd scr' m', scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      PickMem h hp vs R wk1 wk2_64 scr' m' → wp Γ Q X (body (rnd, ())) m') :
    wp Γ Q X (pickRngRndSub h.scratch_buf body) m := by
  refine pick_rng_step_wp (cont := fun r__ => pickRndGrpSub r__ (fun rnd => body (rnd, ())))
    hscr_len hcap hexps hm ?_
  intro r__ scr' m' hscr' hexps' hm'
  exact pick_rnd_grp_wp hFrom r__ (body := fun rnd => body (rnd, ())) fun rnd =>
    hbody rnd scr' m' hscr' hexps' hm'

private theorem pick_clamp_psteps_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {psteps : BitVec 64} {chosen : BitVec 32} {m : Mem 64}
    (hret : ∀ clp : BitVec 64,
      wp Γ Q X (pickClampPstepsRetSub chosen clp) m) :
    wp Γ Q X (pickClampPstepsSub psteps chosen) m := by
  refine wp_join_group (fun _ m1 => m1 = m)
    (fun _ ⟨clp, ⟨⟩⟩ m1 hm1 => by rw [hm1]; exact hret clp)
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)

public theorem xor1_lt_twice_bv {lit : BitVec 32} {n : Nat}
    (hlt : lit.toNat < 2 * n) : (lit ^^^ 1#32).toNat < 2 * n := by
  have hdiv : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
    rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    simp
  rw [BitVec.toNat_xor]
  change (lit.toNat ^^^ 1) < 2 * n
  omega

public theorem xor1_trc_idx_lt {lit : BitVec 32} {h : FullHdr} {vs : ArrVals}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 < vs.tarjan_reach.length := by
  have hnot := xor1_lt_twice_bv hlit
  have hw := (lit ^^^ 1#32).isLt
  have h64 : ((lit ^^^ 1#32).setWidth 64).toNat = (lit ^^^ 1#32).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h4 : (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat = 4 * (lit ^^^ 1#32).toNat := by
    rw [BitVec.toNat_mul, h64]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  omega

public theorem pick_ok_grp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp two_v : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)}
    {m : Mem 64} {lit : BitVec 32}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (htwo : two_v.toNat = 2 * h.cur_vars.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    {body : Tup Val [.bool] → Expr Val Cont [i64]}
    (hbody : ∀ (p : Tup Val [.bool]),
      (p.fst = true → lit.toNat < 2 * h.cur_vars.toNat) → wp Γ Q X (body p) m) :
    wp Γ Q X (pickOkGrpSub two_v h.values lit body) m := by
  refine wp_join_group (ts := [.bool])
    (fun (p : Tup Val [.bool]) m1 => m1 = m ∧ (p.fst = true → lit.toNat < 2 * h.cur_vars.toNat))
    (fun _ p m1 ⟨hm1, hok⟩ => by rw [hm1]; exact hbody p hok)
    (fun _ _ => by
      unfold PickMem at hm
      have hlen_lt : (lit.setWidth 64).toNat < vs.values.length →
          vs.values.length = 2 * h.max_vars.toNat := fun _ => hvals_len
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : lit.toNat < 2 * h.cur_vars.toNat := by
              have hlw := lit.isLt
              have h64 : (lit.setWidth 64).toNat = lit.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              omega
            exact ⟨rfl, fun _ => hlt⟩
        · ftactic => exact ⟨rfl, fun hfalse => by cases hfalse⟩
        · ftactic => exact ⟨rfl, fun hfalse => by cases hfalse⟩)

public theorem pick_one_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp ncl : BitVec 64} {lit : BitVec 32} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)} {m : Mem 64}
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hsc : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    wp Γ Q X (pickOneLitSub hp ncl h.scratch_buf h.tarjan_reach lit) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len hscr_cap hscr_len hm ?_
      intro _b m1 hm1
      refine pick_rng_step_wp (cont := fun _ => _) hscr_len h2200 hexps hm1 ?_
      intro _r scr1 m2 hscr1 hexps1 hm2
      have hnot : (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := xor1_lt_twice_bv hlit
      have htrc_idx : (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 < vs.tarjan_reach.length := by
        have hw := (lit ^^^ 1#32).isLt
        have h64 : ((lit ^^^ 1#32).setWidth 64).toNat = (lit ^^^ 1#32).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        have h4 : (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat = 4 * (lit ^^^ 1#32).toNat := by
          rw [BitVec.toNat_mul, h64]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      unfold PickMem at hm2
      sym =>
        fsteps_nogrp
        ftactic =>
          refine pick_clamp_psteps_wp fun clp => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              exact pick_ret_apply hwk2_cap hwk1 hwk2 hscr1 hexps1 (by unfold PickMem; exact hm2) hQ

public theorem pick_score_grp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp exps eps : BitVec 64} {b : BitVec 32} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (hexps_le : exps.toNat ≤ 1080)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hbody : ∀ sc, wp Γ Q X (body sc) m) :
    wp Γ Q X (pickScoreGrpSub h.scratch_buf exps eps b body) m := by
  refine wp_join_group (ts := [i64]) (fun _ m1 => m1 = m)
    (fun _ sc m1 hm1 => by rw [hm1]; exact hbody sc)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl)

public theorem pick_bin_both_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    {h : FullHdr} {hp ncl exps eps : BitVec 64} {l0 l1 : BitVec 32} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hsc : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr) (hexps_eq : exps.toNat ≤ 1080)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat) (hl1 : l1.toNat < 2 * h.cur_vars.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    wp Γ Q X (pickBinBothSub hp ncl h.scratch_buf exps eps h.tarjan_reach l1 l0) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len hscr_cap hscr_len hm
        fun _b0 m1 hm1 => ?_
      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len hscr_cap hscr_len hm1
        fun _b1 m2 hm2 => ?_
      refine pick_score_grp_wp (b := _b0) hscr_len h2200 hexps_eq hm2 fun _s0 => ?_
      refine pick_score_grp_wp (b := _b1) hscr_len h2200 hexps_eq hm2 fun _s1 => ?_
      sym =>
        fsteps_nogrp
        fcall! hAdd
        ftactic =>
          refine pick_rng_rnd_wp hFrom hscr_len h2200 hexps hm2
            fun _rnd scr1 m3 hscr1 hexps1 hm3 => ?_
          sym =>
            fsteps_nogrp
            fcall! hMul
            ftactic =>
              have hnot0 := xor1_lt_twice_bv hl0
              have hnot1 := xor1_lt_twice_bv hl1
              have hti0 : (l0 ^^^ 1#32).toNat < vs.tarjan_reach.length := by omega
              have hti1 : (l1 ^^^ 1#32).toNat < vs.tarjan_reach.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  try dsimp only [Prod.fst]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try dsimp only [Prod.fst]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i64]) (fun _ m4 => m4 = m3) ?_ ?_
                          · intro _ ⟨clp, ⟨⟩⟩ m4 hm4
                            rw [hm4]; rw [Blocks.get_here]
                            refine wp_join_group (ts := [i32]) (fun _ m5 => m5 = m3) ?_ ?_
                            · intro _ ⟨_chosen, ⟨⟩⟩ m5 hm5
                              rw [hm5]; rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact pick_ret_apply hwk2_cap hwk1 hwk2 hscr1 hexps1 hm3 hQ
                            · intro _ _
                              sym => fsteps_nogrp <;> ftactic => rfl
                          · intro _ _
                            sym => fsteps_nogrp <;> ftactic => rfl

private def PTBox (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wk1 : List (BitVec 32)) (wk2_64 : List (BitVec 64)) (scr : List (BitVec 32))
    (m : Mem 64) : Prop :=
  PickMem h hp vs R wk1 wk2_64 scr m

private def PTValArRest (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wk1 : List (BitVec 32)) (wk2_64 : List (BitVec 64)) (scr : List (BitVec 32)) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆
    array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.scratch_buf scr ⋆ R

private theorem ptBox_to_va {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hm : PTBox h hp vs R wk1 wk2_64 scr m) :
    (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      PTValArRest h hp vs R wk1 wk2_64 scr) m := by
  unfold PTBox PickMem at hm; unfold PTValArRest; exact by framecalc using hm

public theorem pick_large_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    {h : FullHdr} {hp ncl exps eps psteps thr stored : BitVec 64}
    {w0 csz tail_i last_lit : BitVec 32} {two_v : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hsc : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk1_cap : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (htwo_v : two_v = h.cur_vars <<< (1 : Nat))
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hexps : WalkTblExpsOk scr) (hexps_eq : exps.toNat ≤ 1080)
    (hw0_ar : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat)
    (hstored : stored.toNat ≤ h.max_vars.toNat)
    (htail : tail_i.toNat ≤ csz.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    wp Γ Q X (pickLargeTailSub hp ncl two_v h.values h.arena h.scratch_buf exps eps
      h.work_stk1 h.work_stk2 w0 csz stored psteps tail_i last_lit thr) m := by
  subst htwo_v
  unfold dimacsBound at hmx hsc
  refine wp_join_group (ts := [i64, i32, i64]) (fun _ m2 => m2 = m) ?_ ?_
  · intro _ ⟨acc2, ch2, _si2, ⟨⟩⟩ m2 hm2
    rw [hm2]; rw [Blocks.get_here]
    refine wp_join_group (ts := [i64, i32])
      (fun _ m3 =>
        ∃ wk1' wk2' scr',
          wk1'.length = vs.work_stk1.length ∧ wk2'.length = h.max_vars.toNat ∧
          scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
          PickMem h hp vs R wk1' wk2' scr' m3) ?_ ?_
    · intro _ ⟨_acc3, _ch3, ⟨⟩⟩ m3 ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hm3⟩
      rw [Blocks.get_here]
      refine wp_join_group (ts := [i32]) (fun _ m4 => m4 = m3) ?_ ?_
      · intro _ ⟨_chosen, ⟨⟩⟩ m4 hm4
        rw [hm4]; rw [Blocks.get_here]
        refine wp_join_group (ts := [i64]) (fun _ m5 => m5 = m3) ?_ ?_
        · intro _ ⟨clp, ⟨⟩⟩ m5 hm5
          rw [hm5]; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact pick_ret_apply hwk2_cap hwk1' hwk2' hscr' hexps' hm3 hQ
        · intro _ _
          sym => fsteps_nogrp <;> ftactic => rfl
      · intro _ _
        sym => fsteps_nogrp <;> ftactic => rfl
    · intro _ _
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_group (ts := [i64, i32, i32])
              (fun _ m3 =>
                ∃ wk1' wk2' scr',
                  wk1'.length = vs.work_stk1.length ∧ wk2'.length = h.max_vars.toNat ∧
                  scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
                  PickMem h hp vs R wk1' wk2' scr' m3) ?_ ?_
            · intro _ ⟨acc3, ch3, _k3, ⟨⟩⟩ m3 hinv
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic => exact hinv
            · intro _ _
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64, i32])
                    (fun q m3 =>
                      ∃ wk1' wk2' scr',
                        wk1'.length = vs.work_stk1.length ∧
                        wk2'.length = h.max_vars.toNat ∧
                        scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
                        q.snd.fst.toNat ≤ csz.toNat ∧ PTBox h hp vs R wk1' wk2' scr' m3)
                    (fun q _ => csz.toNat - q.snd.fst.toNat) ?_ ?_
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨wk1, wk2_64, scr, hwk1, hwk2, hscr_len, hexps, htail, hm⟩
                  · intro _ ⟨accL, k, ⟨⟩⟩ mL
                      ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hk, hmL⟩ _ih3
                    clear hm hQ
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk_lt : k.toNat < csz.toNat := by assumption
                          have hk1_lt : k.toNat + 1 < 2 ^ 32 := by have := csz.isLt; omega
                          have har_get3 : w0.toNat + k.toNat + 3 < vs.arena.length := by omega
                          have har_idx :
                              (((w0.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4) <
                              vs.arena.length := by
                            have hw0w := w0.isLt; have hkw := k.isLt
                            have hw64 : (w0.setWidth 64).toNat = w0.toNat := by
                              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                            have hk64 : (k.setWidth 64).toNat = k.toNat := by
                              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                            have ha1 : (w0.setWidth 64 + 3#64 + k.setWidth 64).toNat =
                                w0.toNat + 3 + k.toNat := by
                              rw [BitVec.toNat_add, BitVec.toNat_add, hw64, hk64]
                              simp only [BitVec.toNat_ofNat]
                              repeat rw [Nat.mod_eq_of_lt (by omega)]
                            rw [BitVec.toNat_mul, ha1]; simp only [BitVec.toNat_ofNat]
                            rw [Nat.mod_eq_of_lt (by omega)]; omega
                          have hmL_va := ptBox_to_va hmL
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmL_va
                              refine wp_join_group (ts := [i64, i32])
                                (fun _ mN =>
                                  ∃ wk1'' wk2'' scr'',
                                    wk1''.length = vs.work_stk1.length ∧
                                    wk2''.length = h.max_vars.toNat ∧
                                    scr''.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr'' ∧
                                    PTBox h hp vs R wk1'' wk2'' scr'' mN) ?_ ?_
                              · intro _ ⟨accN, chN, ⟨⟩⟩ mN
                                  ⟨wk1'', wk2'', scr'', hwk1'', hwk2'', hscr'', hexps'', hmN⟩
                                clear hmL
                                rw [Blocks.get_here]
                                have hk1_eq : (k + 1).toNat = k.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt hk1_lt]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hk1_eq]; omega
                                  · ftactic =>
                                      exact ⟨wk1'', wk2'', scr'', hwk1'', hwk2'', hscr'',
                                        hexps'', by rw [hk1_eq]; omega, hmN⟩
                              · intro _ hJs2
                                let _lit3 := vs.arena[w0.toNat + k.toNat + 3]'har_get3
                                have hmL_va2 := ptBox_to_va hmL
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      clear hmL_va2
                                      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len
                                        hscr_cap hscr' (by unfold PTBox at hmL; exact hmL)
                                        fun _b m1 hm1 => ?_
                                      refine pick_score_grp_wp (b := _b) hscr' h2200 hexps_eq
                                        hm1 fun _sc => ?_
                                      clear hmL
                                      have hm1_b : PTBox h hp vs R wk1' wk2' scr' m1 := hm1
                                      clear hm1
                                      sym =>
                                        fsteps_nogrp
                                        fcall! hAdd
                                        ftactic =>
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr',
                                                  hexps', hm1_b⟩
                                            · ftactic =>
                                                exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr',
                                                  hexps', hm1_b⟩
                                  · ftactic =>
                                      clear hmL_va2
                                      exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hmL⟩
                                  · ftactic =>
                                      clear hmL_va2
                                      exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hmL⟩
                      · ftactic =>
                          exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps',
                            by unfold PTBox at hmL; exact hmL⟩
        · ftactic => exact ⟨wk1, wk2_64, scr, hwk1, hwk2, hscr_len, hexps, hm⟩
        · ftactic => exact ⟨wk1, wk2_64, scr, hwk1, hwk2, hscr_len, hexps, hm⟩
  · intro _ _
    obtain ⟨R_wk, hm_wk⟩ : ∃ R_wk : Mem 64 → Prop,
        (array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆ R_wk) m :=
      ⟨_, by unfold PickMem at hm; exact by framecalc using hm⟩
    clear hm hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun p m2 => m2 = m ∧ p.snd.fst.toNat ≤ stored.toNat)
          (fun p _ => stored.toNat - p.snd.fst.toNat) ?_ ?_
        · intro _ _
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, Nat.zero_le _⟩
        · intro _ ⟨acc2, sidx, ⟨⟩⟩ m2 ⟨hm2, hsidx⟩ _ih2
          rw [Blocks.get_here]
          rw [hm2]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hs_lt : sidx.toNat < stored.toNat := by assumption
                have hwk2_s : sidx.toNat < wk2_64.length := by omega
                have hwk2_i : (sidx * 8#64).toNat / 8 < wk2_64.length := by
                  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                sym =>
                  fsteps_nogrp
                  fcall! hAdd
                  ftactic =>
                    have hwk1_s : sidx.toNat < wk1.length := by omega
                    have hwk1_i : (sidx * 4#64).toNat / 4 < wk1.length := by
                      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have hs1_eq : (sidx + 1).toNat = sidx.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rw [hs1_eq]; omega
                      · ftactic => exact ⟨rfl, by rw [hs1_eq]; omega⟩
            · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Walk
