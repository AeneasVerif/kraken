/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Compact.VarsState
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# FrameCalc WP Proof for `kissat_compact_variables` (`Proofs.Compact.kissat_compact_variables`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.fcall.v2 true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat bv32_shr1_toNat
open LeanQbe.T.FC.Ext hiding bv64_mul4_div4 bv64_add1_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `StateLens` Workspace & Extracted Sub-Expressions -/

c0_arr_set_lens!

@[reducible] private def varsSetLens (h : FullHdr) :=
  arrSetLens h compactVarsArrs compactVarsArrs_nodup

local notation "varsLens" h:max => SetLens.toStateLens (varsSetLens h)

private theorem varsArrSet_eq_ws (h : FullHdr) (vs : ArrVals) :
    ArrSet h compactVarsArrs vs = Ws.At (varsLens h) vs :=
  arrSet_eq_wsAt h compactVarsArrs compactVarsArrs_nodup vs

private theorem ws_eq_varsArrSet (h : FullHdr) (vs : ArrVals) :
    Ws.At (varsLens h) vs = ArrSet h compactVarsArrs vs :=
  wsAt_eq_arrSet h compactVarsArrs compactVarsArrs_nodup vs

private theorem varsWs_congr {h : FullHdr} {v1 v2 : ArrVals}
    (heq : ∀ a ∈ compactVarsArrs, v1 a = v2 a := by arr_congr) :
    Ws.At (varsLens h) v1 = Ws.At (varsLens h) v2 := by
  rw [ws_eq_varsArrSet, ws_eq_varsArrSet, ArrSet.congr_vals heq]

private def VarsHdrBox (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ swpSchedRegion h ⋆ R

private theorem sep_comm_mem {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) : (Q ⋆ P) m :=
  Std.ExtHashMap.sep_comm P Q ▸ h

private theorem vars_box_in {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.toBytes.At hp) ⋆ Ws.At (varsLens h) vs ⋆ swpSchedRegion h ⋆ R) m) :
    (VarsHdrBox hp h R ⋆ Ws.At (varsLens h) vs) m := by
  have heq : ∀ P W S R : Mem 64 → Prop,
      (((P ⋆ W) ⋆ S) ⋆ R) = (((P ⋆ S) ⋆ R) ⋆ W) := fun _ _ _ _ => by ac_rfl
  unfold VarsHdrBox
  exact sep_cast hm (heq _ _ _ _)

private theorem vars_box_out {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VarsHdrBox hp h R ⋆ Ws.At (varsLens h) vs) m) :
    (Eq (h.toBytes.At hp) ⋆ Ws.At (varsLens h) vs ⋆ swpSchedRegion h ⋆ R) m := by
  have heq : ∀ P W S R : Mem 64 → Prop,
      (((P ⋆ S) ⋆ R) ⋆ W) = (((P ⋆ W) ⋆ S) ⋆ R) := fun _ _ _ _ => by ac_rfl
  unfold VarsHdrBox at hm
  exact sep_cast hm (heq _ _ _ _)

private theorem vars_unfocus_hdr {P W S R : Mem 64 → Prop} {m : Mem 64}
    (hm : (W ⋆ (P ⋆ (S ⋆ R))) m) : (((P ⋆ W) ⋆ S) ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_unfocus_cl {P W R_cl : Mem 64 → Prop} {m : Mem 64}
    (hm : (W ⋆ (P ⋆ R_cl)) m) : ((P ⋆ W) ⋆ R_cl) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_cl_in {P W S R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((P ⋆ W) ⋆ S) ⋆ R) m) : ((P ⋆ W) ⋆ (S ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_cl_out {P W S R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((P ⋆ W) ⋆ (S ⋆ R)) m) : (((P ⋆ W) ⋆ S) ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_hdr_r_to_l {P W S R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ (W ⋆ (S ⋆ R))) m) : (((P ⋆ W) ⋆ S) ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_tail_in {P W S R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((P ⋆ W) ⋆ S) ⋆ R) m) : (P ⋆ ((W ⋆ S) ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_open {H W Swp R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((H ⋆ W) ⋆ Swp) ⋆ R) m) : (Swp ⋆ ((H ⋆ W) ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_focus {Sch H W R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sch ⋆ ((H ⋆ W) ⋆ R)) m) : (W ⋆ (H ⋆ (Sch ⋆ R))) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_init {Gu Fl Wk1 Wr H Sch R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((Gu ⋆ (Fl ⋆ (Wk1 ⋆ Wr))) ⋆ (H ⋆ (Sch ⋆ R))) m) :
    (H ⋆ Gu ⋆ Fl ⋆ Sch ⋆ Wk1 ⋆ (Wr ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_step_in {H Gu Fl Sch Wk1 R_swp : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ Gu ⋆ Fl ⋆ Sch ⋆ Wk1 ⋆ R_swp) m) : (Fl ⋆ Sch ⋆ Wk1 ⋆ (H ⋆ Gu ⋆ R_swp)) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_step_out {H Gu Fl Sch Wk1 R_swp : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fl ⋆ Sch ⋆ Wk1 ⋆ (H ⋆ Gu ⋆ R_swp)) m) : (H ⋆ Gu ⋆ Fl ⋆ Sch ⋆ Wk1 ⋆ R_swp) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_gu {H Gu Fl Sch Wk1 R_swp : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (Gu ⋆ (Fl ⋆ (Sch ⋆ (Wk1 ⋆ R_swp))))) m) :
    (H ⋆ Gu ⋆ Fl ⋆ Sch ⋆ Wk1 ⋆ R_swp) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_close1 {H Gu Fl Sch Wk1 Wr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ Gu ⋆ Fl ⋆ Sch ⋆ Wk1 ⋆ (Wr ⋆ R)) m) :
    (Sch ⋆ (H ⋆ (Gu ⋆ (Fl ⋆ (Wk1 ⋆ (Wr ⋆ R)))))) m :=
  sep_cast hm (by ac_rfl)

private theorem vars_sep_swp_close2 {W Swp H R : Mem 64 → Prop} {m : Mem 64}
    (hm : (W ⋆ (Swp ⋆ (H ⋆ R))) m) : (((H ⋆ W) ⋆ Swp) ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private abbrev midVals (vs : ArrVals) (mid : VarsMidSt vs) : ArrVals :=
  mid.apply vs vs.trail vs.trail_pos vs.frame_trail vs.frame_dec vs.glue_used

@[simp] private theorem apply_get_values (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .values = m.valsL := rfl
@[simp] private theorem apply_get_flags (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .flags = m.flagsL := rfl
@[simp] private theorem apply_get_level (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .level = m.levelL := rfl
@[simp] private theorem apply_get_reason (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .reason = m.reasonL := rfl
@[simp] private theorem apply_get_trail (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .trail = t := rfl
@[simp] private theorem apply_get_trail_pos (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .trail_pos = tp := rfl
@[simp] private theorem apply_get_frame_trail (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .frame_trail = ft := rfl
@[simp] private theorem apply_get_frame_dec (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .frame_dec = fd := rfl
@[simp] private theorem apply_get_phases (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .phases = m.phL := rfl
@[simp] private theorem apply_get_phases_target (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .phases_target = m.ptL := rfl
@[simp] private theorem apply_get_phases_best (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .phases_best = m.pbL := rfl
@[simp] private theorem apply_get_walk_best (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .walk_best = m.wbL := rfl
@[simp] private theorem apply_get_score (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .score = m.scL := rfl
@[simp] private theorem apply_get_q_stamp (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .q_stamp = m.qsL := rfl
@[simp] private theorem apply_get_q_prev (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .q_prev = m.qpL := rfl
@[simp] private theorem apply_get_q_next (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .q_next = m.qnL := rfl
@[simp] private theorem apply_get_pos (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .pos = m.posL := rfl
@[simp] private theorem apply_get_ws1 (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .work_stk1 = vs.work_stk1 := rfl
@[simp] private theorem apply_get_ws2 (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .work_stk2 = vs.work_stk2 := rfl
@[simp] private theorem apply_get_glue_used (vs : ArrVals) (t tp ft fd gu : List (BitVec 32))
    (m : VarsMidSt vs) : (m.apply vs t tp ft fd gu).get .glue_used = gu := rfl

local macro "focus_vars " t:term " at " h:ident : tactic =>
  `(tactic| (focus_slice $t at $h:ident;
             try simp (discharger := decide) only [
               ArrVals.get_set_self_get, ArrVals.get_set_ne_get,
               apply_get_values, apply_get_flags, apply_get_level, apply_get_reason,
               apply_get_trail, apply_get_trail_pos, apply_get_frame_trail, apply_get_frame_dec,
               apply_get_phases, apply_get_phases_target, apply_get_phases_best,
               apply_get_walk_best, apply_get_score, apply_get_q_stamp, apply_get_q_prev,
               apply_get_q_next, apply_get_pos, apply_get_ws1, apply_get_ws2,
               apply_get_glue_used] at $h:ident;
             try dsimp only [ArrVals.get] at $h:ident))

local macro "unfocus_vars " "at " h:ident : tactic =>
  `(tactic| (unfocus_slice at $h:ident;
             try dsimp only [id, SetLens.set, varsSetLens, arrSetLens] at $h:ident))

noncomputable section
private c0_subexpr_slice! varsEntrySliceSub from kissat_compact_variables_body at []
  cut [raw k_body at [to_group]]
private c0_subexpr! varsQsiSub from kissat_compact_variables_body at [to_group, entry]
private c0_subexpr! varsAfterQsiSub from kissat_compact_variables_body at [to_group, body 0]
private c0_subexpr! varsMfLoopSub from varsAfterQsiSub at [to_group, entry]
private c0_subexpr! varsLoop2Sub from varsAfterQsiSub at [to_group, body 0, to_group]
private c0_subexpr_slice! varsLoop2SliceSub from varsAfterQsiSub at [to_group, body 0, to_group]
  cut [raw k_exit at [body 0, to_jnz, jnzF]]
private c0_subexpr! varsLoop2MfSub from varsLoop2Sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]
private c0_subexpr! varsLoop2RegSub from varsLoop2Sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]
private c0_subexpr! varsRsnSub from varsLoop2RegSub at [to_group, body 0, to_group, entry]
private c0_subexpr! varsAfterLoop2Sub from varsLoop2Sub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! varsLoop3Sub from varsAfterLoop2Sub at [to_group]
  cut [raw k_exit at [body 0, to_jnz, jnzF]]
private c0_subexpr! varsLoop3StepSub from varsLoop3Sub at [body 0, to_jnz, jnzT]
private c0_subexpr! varsAfterLoop3Sub from varsAfterLoop2Sub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! varsCurLvlPosSub from varsAfterLoop3Sub at
  [to_group, entry, to_jnz, jnzT]
private c0_subexpr_slice! varsTrailSliceSub from varsCurLvlPosSub at [to_group]
  cut [raw k_exit at [body 0, to_jnz, jnzF]]
private c0_subexpr! varsFdecLoopSub from varsCurLvlPosSub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! varsPostClSub from varsAfterLoop3Sub at [to_group, body 0]
private c0_subexpr! varsSwpSub from varsPostClSub at [to_group, entry]
private c0_subexpr! varsSwpLoopSub from varsSwpSub at [to_jnz, jnzT, to_group]
private c0_subexpr! varsSwpStepSub from varsSwpSub at
  [to_jnz, jnzT, to_group, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry]
private c0_subexpr! varsPostClTailSub from varsPostClSub at [to_group, body 0]
private c0_subexpr! varsTailIfSub from varsPostClTailSub at [to_group, entry]
end

/-! ## 2. Phase Helpers (`qsi`, `mf`, `loop2`, `loop3`, `cur_level`, `swp`, `tail`) -/

private theorem bv32_add1_toNat {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem vars_bv32_remap_eq (mv x : BitVec 32) (hmv : mv.toNat < 2 ^ 31) :
    (mv <<< (1 : Nat)) ||| (x &&& 1#32) = BitVec.ofNat 32 (2 * mv.toNat + x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

private theorem vars_qsi_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) (Jq : Cont [i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs)
    (hm : (Eq (h.toBytes.At hp) ⋆ Ws.At (varsLens h) vs ⋆ swpSchedRegion h ⋆ R) m)
    (hJq : ∀ qsi_new : BitVec 64, Jq (qsi_new, ()) m) :
    wp Γ Q X (varsQsiSub hp old_cv h.q_next h.work_stk1 (Jq, ())) m := by
  have hqn := hL.q_next; have hwk1 := hL.work_stk1
  focus_vars [.q_next, .work_stk1] at hm
  unfold varsQsiSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hqsi_lt : h.q_search_idx.toNat < old_cv.toNat := hc
      have hqsi_m4 : (h.q_search_idx * 4#64).toNat / 4 < vs.work_stk1.length := by
        rw [(vars_mul48_bd h.q_search_idx (by omega)).1]; omega
    fsteps_nogrp
    floop_inv
      (inv := fun (_qsi, _srch, qcur, qst, ()) => qst.toNat ≤ old_cv.toNat)
      (μ := fun (_, _, _, qst, ()) => old_cv.toNat - qst.toNat)
    · fjump
      ftactic => exact Nat.zero_le _
    · fjoin0_same
      · fjoin_same
        fsteps_nogrp
      · fsteps_nogrp
        ftactic =>
          have hqc_lt : qcur.toNat < old_cv.toNat := by assumption
          have hqs_lt : qst.toNat < old_cv.toNat := by assumption
          have h4c := (vars_mul48_bd qcur (by omega)).1
          have hwk_c : (qcur * 4#64).toNat / 4 < vs.work_stk1.length := by rw [h4c]; omega
          have hqn_c : (qcur * 4#64).toNat / 4 < vs.q_next.length := by rw [h4c]; omega
          have hqs1 : (qst + 1#64).toNat = qst.toNat + 1 := Common.bv64_add1_toNat (by omega)
        fsteps_nogrp
        fjoin_same
        · fsteps
          all_goals tactic => erw [hqs1]; omega
        · fsteps_nogrp

private theorem vars_mf_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (old_cv ncv : BitVec 64) (R_hdr : Mem 64 → Prop)
    (m : Mem 64) (J_mf : Cont [i64, i8, i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hm : (R_hdr ⋆ Ws.At (varsLens h) vs) m)
    (hJ_mf : ∀ stMF : VarsMfSt vs ncv.toNat old_cv.toNat,
      J_mf (stMF.mf_nv, stMF.mf_val, stMF.nv_exit, ()) m) :
    wp Γ Q X (varsMfLoopSub ncv h.values h.level h.work_stk2 0#8 (J_mf, ())) m := by
  focus_vars [.values, .level, .work_stk2] at hm
  unfold varsMfLoopSub
  sym =>
    floop_inv
      (inv := fun (nv, ()) => nv.toNat ≤ ncv.toNat)
      (μ := fun (nv, ()) => ncv.toNat - nv.toNat)
    · fjump
      ftactic => exact Nat.zero_le _
    · fsteps_nogrp
      · ftactic =>
          have hnv_lt : nv.toNat < ncv.toNat := hc
          obtain ⟨hnv_wk, hnv4_div, hnv_idx, hov_lt_old, hov_v0, hov_lv, hnv1,
            hov_lt_v, hov_lt_l⟩ :=
            vars_mf_loop_bds hmax_bd' hold_le hncv_le hL hstk_lt hnv_lt
        fsteps_nogrp
        fjoin0_same
        · fsteps_nogrp
          all_goals tactic => erw [hnv1]; omega
        · fsteps_nogrp
          ftactic =>
            have hlv0 : vs.level[(vs.work_stk2[nv.toNat]'hnv_wk).toNat]? = some 0#32 := by
              have h_ : vs.level[(vs.work_stk2[nv.toNat]'hnv_wk).toNat]'hov_lt_l = 0#32 := by
                assumption
              rw [List.getElem?_eq_getElem hov_lt_l, h_]
            have hvv_ne8 :
                vs.values[2 * (vs.work_stk2[nv.toNat]'hnv_wk).toNat]'hov_lt_v ≠ 0#8 := by
              intro h0; exact hc (by simp [h0])
            have hov_lt' : (vs.work_stk2[nv.toNat]'hnv_wk).toNat < old_cv.toNat := by
              have htmp := (hstk_lt nv.toNat hnv_lt).2
              rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
            exact hJ_mf ⟨nv, _, nv, Or.inr ⟨hnv_lt, vs.work_stk2[nv.toNat]'hnv_wk,
              List.getElem?_eq_getElem hnv_wk, hov_lt', hlv0,
              by simp [List.getElem?_eq_getElem hov_lt_v], hvv_ne8⟩⟩
      · ftactic => exact hJ_mf ⟨0xFFFFFFFFFFFFFFFF#64, 0#8, nv, Or.inl rfl⟩

private theorem vars_loopA_reg_rsn_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs vCur : ArrVals) (R_hdr : Mem 64 → Prop)
    (nv old_cv : BitVec 64) (ov : BitVec 32) (vp : BitVec 8) (rv : BitVec 32)
    (m : Mem 64) (J_rsn : Cont [])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs)
    (hv_wk1 : vCur.work_stk1 = vs.work_stk1)
    (hrsn0_len : vCur.reason.length = vs.reason.length)
    (hlvL_len : vCur.level.length = vs.level.length)
    (hwk : vs.work_stk2[nv.toNat]? = some ov)
    (_hnv_le_ov : nv.toNat ≤ ov.toNat) (hov_lt_old : ov.toNat < old_cv.toNat)
    (hvp_eq : vp = vs.values[2 * ov.toNat]?.getD 0#8)
    (hrv_eq : rv = vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32)
    (hlv_tail : vCur.level[ov.toNat]? = vs.level[ov.toNat]?)
    (hrsn_tail : ∀ k, nv.toNat ≤ k → vCur.reason[k]? = vs.reason[k]?)
    (hrsn_prev : VarsRsnOk nv.toNat old_cv.toNat
      vs.work_stk2 vs.work_stk1 vs.values vs.level vs.reason vCur.reason)
    (hm : (R_hdr ⋆ Ws.At (varsLens h) vCur) m)
    (hJ_rsn : ∀ (stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat) (m' : Mem 64),
      (R_hdr ⋆ Ws.At (varsLens h) (vCur.set .reason stR.rsnL)) m' → J_rsn () m') :
    wp Γ Q X (varsRsnSub old_cv h.level h.reason h.work_stk1 nv ov vp rv (J_rsn, ())) m := by
  have hnv4 := (vars_mul48_bd nv (by omega)).1
  have hnv_rs : (nv * 4#64).toNat / 4 < vCur.reason.length := by
    rw [hnv4, hrsn0_len]; have := hL.reason; omega
  have hov4 : (ov.setWidth 64 * 4#64).toNat / 4 = ov.toNat := by
    have := (vars_mul48_bd (ov.setWidth 64) (by rw [bv32_setWidth64_toNat]; omega)).1
    rwa [bv32_setWidth64_toNat] at this
  have hov_lv : (ov.setWidth 64 * 4#64).toNat / 4 < vCur.level.length := by
    rw [hov4, hlvL_len]; have := hL.level; omega
  have hlv_ov_bd : ov.toNat < vCur.level.length := by rw [hlvL_len]; have := hL.level; omega
  have hlv_get : vCur.level[ov.toNat]'hlv_ov_bd = vs.level[ov.toNat]?.getD 0#32 := by
    have h1 := (List.getElem?_eq_getElem hlv_ov_bd).symm.trans hlv_tail
    rw [← h1, Option.getD_some]
  have hwk_n : (vs.work_stk2[nv.toNat]?.getD 0#32).toNat = ov.toNat := by
    rw [hwk, Option.getD_some]
  let mkSt (rs1 : List (BitVec 32)) (hlen_rs : rs1.length = vCur.reason.length)
      (hrv_at : rs1 = vCur.reason.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1 vs.values
        vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat))
      (hrs_set : ∃ v, rs1 = vCur.reason.set nv.toNat v) :
      VarsLoop2RsnSt vs nv.toNat old_cv.toNat :=
    ⟨rs1, hlen_rs.trans hrsn0_len, hrv_at ▸ vars_rsnOk_step hrsn_prev (by omega) rfl,
      fun k hk => by
        rcases hrs_set with ⟨v, rfl⟩; rw [List.getElem?_set_ne (by omega)]
        exact hrsn_tail k (by omega)⟩
  have h7f (x : BitVec 32) : (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by wnf_omega
  focus_vars [.level, .reason, .work_stk1] at hm
  unfold varsRsnSub
  sym =>
    fjoin0_same (vp = 0#8 ∨ vs.level[ov.toNat]?.getD 0#32 = 0#32 ∨
      ¬(rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32))
    · ftactic => rename_i _ hcond
      fjoin0 (fun m3 => ∃ stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat,
        (R_hdr ⋆ Ws.At (varsLens h) (vCur.set .reason stR.rsnL)) m3)
      · ftactic =>
          rename_i _ m3 stR hm3
          exact (wp_jump _ _).mpr (hJ_rsn stR m3 hm3)
      · ftactic => rename_i J3 hJ3
        fjoin0_same (vp = 0#8 ∨ vs.level[ov.toNat]?.getD 0#32 = 0#32)
        · ftactic => rename_i _ hvp_or_lv
          fsteps_nogrp
          ftactic =>
            rename_i _ pk pk_h hlen_rs hm_rs
            subst pk_h
            unfocus_vars at hm_rs
            rw [varsWs_congr (v2 := vCur.set .reason (vCur.reason.set nv.toNat 0xFFFFFFFF#32))]
              at hm_rs
            have hrv_at : vCur.reason.set nv.toNat 0xFFFFFFFF#32 =
                vCur.reason.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1 vs.values
                  vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
              rw [hwk_n, vars_rsnAt_neg1]; rwa [← hvp_eq]
            exact ⟨mkSt _ hlen_rs hrv_at ⟨0xFFFFFFFF#32, rfl⟩, sep_comm_mem hm_rs⟩
        · fsteps_nogrp
          · ftactic =>
              have hvp_ne : vs.values[2 * ov.toNat]?.getD 0#8 ≠ 0#8 := by
                have hvp_s : vp.signExtend 32 ≠ 0#32 := by assumption
                rw [← hvp_eq]; exact fun h0 => hvp_s (by rw [h0]; rfl)
              have hlv_ne : vs.level[ov.toNat]?.getD 0#32 ≠ 0#32 := by
                have hlv_lt0 : (0#32 : BitVec 32).toNat <
                    (vCur.level[ov.toNat]'hlv_ov_bd).toNat := by assumption
                rw [hlv_get] at hlv_lt0
                exact fun h0 => by rw [h0] at hlv_lt0; simp at hlv_lt0
              rename_i _ pk pk_h hlen_rs hm_rs
              subst pk_h
              unfocus_vars at hm_rs
              rw [varsWs_congr (v2 := vCur.set .reason (vCur.reason.set nv.toNat rv))] at hm_rs
              have hnb : ¬(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                  (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) := by
                rcases hcond with h0 | h0 | h0
                · exact absurd (by rwa [← hvp_eq]) hvp_ne
                · exact absurd h0 hlv_ne
                · rwa [← hrv_eq]
              have hrv_at : vCur.reason.set nv.toNat rv =
                  vCur.reason.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1 vs.values
                    vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
                rw [hwk_n, vars_rsnAt_keep hvp_ne hlv_ne hnb, ← hrv_eq]
              exact ⟨mkSt _ hlen_rs hrv_at ⟨rv, rfl⟩, sep_comm_mem hm_rs⟩
          · ftactic =>
              refine Or.inr ?_
              have h_ : vCur.level[ov.toNat]'hlv_ov_bd = 0#32 :=
                BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by wnf_omega)))
              rwa [← hlv_get]
          · ftactic => exact Or.inl (bv8_sext32_eq0_of_eq0 (by simpa using hc))
    · fsteps_nogrp
      · ftactic =>
          have hvp_ne : vs.values[2 * ov.toNat]?.getD 0#8 ≠ 0#8 := by
            have hvp_s : vp.signExtend 32 ≠ 0#32 := by assumption
            rw [← hvp_eq]; exact fun h0 => hvp_s (by rw [h0]; rfl)
          have hlv_ne : vs.level[ov.toNat]?.getD 0#32 ≠ 0#32 := by
            have hlv_lt0 : (0#32 : BitVec 32).toNat <
                (vCur.level[ov.toNat]'hlv_ov_bd).toNat := by assumption
            rw [hlv_get] at hlv_lt0
            exact fun h0 => by rw [h0] at hlv_lt0; simp at hlv_lt0
          have hrn : vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
            rw [← hrv_eq]; assumption
          have hrb : (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := by
            rw [← hrv_eq]; assumption
        fjoin0 (fun m4 => ∃ stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat,
          (R_hdr ⋆ Ws.At (varsLens h) (vCur.set .reason stR.rsnL)) m4)
        · ftactic =>
            rename_i _ m4 stR hm4
            exact (wp_jump _ _).mpr (hJ_rsn stR m4 hm4)
        · ftactic =>
            let idx2 := (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32).toNat % 2 ^ 31 / 2
            have hidx2_rv : rv.toNat % 2 ^ 31 / 2 = idx2 := by dsimp only [idx2]; rw [hrv_eq]
          fjoin0_same (¬(idx2 < old_cv.toNat ∧
              vs.work_stk1[idx2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32))
          · ftactic => rename_i _ hno
            fsteps_nogrp
            ftactic =>
              rename_i _ pk pk_h hlen_rs hm_rs
              subst pk_h
              unfocus_vars at hm_rs
              rw [varsWs_congr (v2 := vCur.set .reason (vCur.reason.set nv.toNat 0xFFFFFFFF#32))]
                at hm_rs
              have hno' : ¬(((vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat /
                  2) < old_cv.toNat ∧ vs.work_stk1[(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                    0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) := by
                rwa [h7f]
              have hrv_at : vCur.reason.set nv.toNat 0xFFFFFFFF#32 =
                  vCur.reason.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1
                    vs.values vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
                rw [hwk_n, vars_rsnAt_bin_neg1 hvp_ne hlv_ne hrn hrb hno']
              exact ⟨mkSt _ hlen_rs hrv_at ⟨0xFFFFFFFF#32, rfl⟩, sep_comm_mem hm_rs⟩
          · fsteps_nogrp
            · ftactic =>
                let ov2 := (rv &&& 0x7FFFFFFF#32) >>> (1 : Nat)
                have hov2_eq : ov2.toNat = idx2 := by
                  dsimp only [ov2, idx2]; rw [hrv_eq]; wnf_omega
                have hidx2_lt : idx2 < old_cv.toNat := by omega
                have hov2_bd : (ov2.setWidth 64 * 4#64).toNat / 4 < vCur.work_stk1.length := by
                  have h1 := (vars_mul48_bd (ov2.setWidth 64)
                    (by rw [bv32_setWidth64_toNat, hov2_eq]; omega)).1
                  rw [h1, bv32_setWidth64_toNat, hov2_eq, hv_wk1]; have := hL.work_stk1; omega
                have hidx2_bd : idx2 < vCur.work_stk1.length := by
                  rw [hv_wk1]; have := hL.work_stk1; omega
                have hwk_idx2 : vCur.work_stk1[idx2]'hidx2_bd =
                    vs.work_stk1[idx2]?.getD 0xFFFFFFFF#32 := by
                  have h_ : idx2 < vs.work_stk1.length := by rwa [← hv_wk1]
                  have h1 : vCur.work_stk1[idx2]? = vs.work_stk1[idx2]? := by rw [hv_wk1]
                  have h2 := (List.getElem?_eq_getElem hidx2_bd).symm.trans h1
                  rw [← h2, Option.getD_some]
              fsteps_nogrp
              · ftactic =>
                  have h_eq_ld : vCur.work_stk1[rv.toNat % 2 ^ 31 / 2]'(by omega) =
                      vCur.work_stk1[idx2]'hidx2_bd := by congr 1
                  have hmv : vs.work_stk1[idx2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                    rw [← hwk_idx2, ← h_eq_ld]; exact hc
                  have hov2_lt' : (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                      0x7FFFFFFF#32).toNat / 2 < old_cv.toNat := by rwa [h7f]
                  have hmv' : vs.work_stk1[(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                      0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                    rwa [h7f]
                  rename_i _ rs1 pk_h hlen_rs hm_rs
                  unfocus_vars at hm_rs
                  rw [varsWs_congr (v2 := vCur.set .reason rs1)] at hm_rs
                  have hrv_at : rs1 = vCur.reason.set nv.toNat (VarsRsnAt old_cv.toNat
                      vs.work_stk1 vs.values vs.level vs.reason
                      (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
                    rw [pk_h, hwk_n, vars_rsnAt_bin_ok hvp_ne hlv_ne hrn hrb hov2_lt' hmv']
                    apply congrArg (vCur.reason.set nv.toNat)
                    have h_w : vCur.work_stk1[rv.toNat % 2 ^ 31 / 2]'(by omega) =
                        vs.work_stk1[(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                          0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
                      rw [h_eq_ld, hwk_idx2, h7f]
                    rw [h_w, hrv_eq]; c0_bv_bit_grind
                  exact ⟨mkSt rs1 hlen_rs hrv_at ⟨_, pk_h⟩, sep_comm_mem hm_rs⟩
              · ftactic =>
                  rintro ⟨_, hne⟩
                  have h_eq_ld : vCur.work_stk1[rv.toNat % 2 ^ 31 / 2]'(by omega) =
                      vCur.work_stk1[idx2]'hidx2_bd := by congr 1
                  rw [h_eq_ld, hwk_idx2] at hc; exact hne hc
            · ftactic => rintro ⟨hlt, _⟩; omega
      · ftactic => exact Or.inr (Or.inr fun ⟨_, hrb⟩ => hrb hc)
      · ftactic => exact Or.inr (Or.inr fun ⟨hrn, _⟩ => hrn hc)
      · ftactic =>
          refine Or.inr (Or.inl ?_)
          have h_ : vCur.level[ov.toNat]'hlv_ov_bd = 0#32 :=
            BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by wnf_omega)))
          rwa [← hlv_get]
      · ftactic => exact Or.inl (bv8_sext32_eq0_of_eq0 (by simpa using hc))

private theorem vars_loop2_reg_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (fl1 : List (BitVec 32))
    (ov : BitVec 32) (R_hdr : Mem 64 → Prop) (m_fl : Mem 64) (J_b : Cont [i64, i64, i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hnv_lt : st2.nv.toNat < ncv.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk : vs.work_stk2[st2.nv.toNat]? = some ov)
    (hnv_le_ov : st2.nv.toNat ≤ ov.toNat) (hov_lt_old : ov.toNat < old_cv.toNat)
    (hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlen_fl1 : fl1.length = st2.mid.flagsL.length)
    (hm_fl : (R_hdr ⋆ Ws.At (varsLens h) ((midVals vs st2.mid).set .flags fl1)) m_fl)
    (hJ_b : ∀ (stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat) (m' : Mem 64),
      (R_hdr ⋆ Ws.At (varsLens h) (midVals vs stB.mid)) m' →
        J_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m') :
    wp Γ Q X
      (varsLoop2RegSub old_cv h.values h.level h.reason h.phases h.phases_target h.phases_best
        h.walk_best h.score h.q_stamp h.pos h.work_stk1 st2.nv st2.tgt_asg st2.bst_asg
        st2.n_unass ov (J_b, ())) m_fl := by
  have hnv_60 : st2.nv.toNat < 2 ^ 60 := by omega
  have hnv_63 : st2.nv.toNat < 2 ^ 63 := by omega
  have hov_60 : (ov.setWidth 64).toNat < 2 ^ 60 := by rw [bv32_setWidth64_toNat]; omega
  have hov_63 : (ov.setWidth 64).toNat < 2 ^ 63 := by omega
  have hnv4_div := (vars_mul48_bd st2.nv hnv_60).1
  have hnv8_div := (vars_mul48_bd st2.nv hnv_60).2.2.1
  have hov4_div := (vars_mul48_bd (ov.setWidth 64) hov_60).1
  have hov8_div := (vars_mul48_bd (ov.setWidth 64) hov_60).2.2.1
  have hov_20 : 2 * ov.toNat < st2.mid.valsL.length := by rw [st2.mid.hvals, hL.values]; omega
  have hov_v0 : ((ov.setWidth 64) <<< (1 : Nat)).toNat < st2.mid.valsL.length := by
    rw [vars_shl1_nat hov_63, bv32_setWidth64_toNat]; exact hov_20
  have hov_v1_nat : ((ov.setWidth 64 <<< (1 : Nat)) ||| 1#64).toNat < st2.mid.valsL.length := by
    rw [vars_shl1_or1_nat hov_63, bv32_setWidth64_toNat, st2.mid.hvals, hL.values]; omega
  have hov_lv' : ov.toNat < st2.mid.levelL.length := by rw [st2.mid.hlevel]; have := hL.level; omega
  have hov_rs' : ov.toNat < st2.mid.reasonL.length := by
    rw [st2.mid.hreason]; have := hL.reason; omega
  have hov_ph' : ov.toNat < st2.mid.phL.length := by rw [st2.mid.hph]; have := hL.phases; omega
  have hov_pt' : ov.toNat < st2.mid.ptL.length := by
    rw [st2.mid.hpt]; have := hL.phases_target; omega
  have hov_pb' : ov.toNat < st2.mid.pbL.length := by rw [st2.mid.hpb]; have := hL.phases_best; omega
  have hov_wb' : ov.toNat < st2.mid.wbL.length := by rw [st2.mid.hwb]; have := hL.walk_best; omega
  have hov_sc' : ov.toNat < st2.mid.scL.length := by rw [st2.mid.hsc]; have := hL.score; omega
  have hov_qs' : ov.toNat < st2.mid.qsL.length := by rw [st2.mid.hqs]; have := hL.q_stamp; omega
  have hnv_v0 : (st2.nv <<< 1#64).toNat < st2.mid.valsL.length := by
    rw [bv64_shl1_bv_toNat (by omega), st2.mid.hvals, hL.values]; omega
  have hnv_v1 : ((st2.nv <<< 1#64) ||| 1#64).toNat < st2.mid.valsL.length := by
    rw [vars_shl1_or1 hnv_63, st2.mid.hvals, hL.values]; omega
  have hnv_lv : (st2.nv * 4#64).toNat / 4 < st2.mid.levelL.length := by
    rw [hnv4_div, st2.mid.hlevel]; have := hL.level; omega
  have hov_lv : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.levelL.length := by
    rwa [hov4_div, bv32_setWidth64_toNat]
  have hov_rs : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.reasonL.length := by
    rwa [hov4_div, bv32_setWidth64_toNat]
  have hnv_ph : st2.nv.toNat < st2.mid.phL.length := by rw [st2.mid.hph]; have := hL.phases; omega
  have hov_ph : (ov.setWidth 64).toNat < st2.mid.phL.length := by rwa [bv32_setWidth64_toNat]
  have hnv_pt : st2.nv.toNat < st2.mid.ptL.length := by
    rw [st2.mid.hpt]; have := hL.phases_target; omega
  have hov_pt : (ov.setWidth 64).toNat < st2.mid.ptL.length := by rwa [bv32_setWidth64_toNat]
  have hnv_pb : st2.nv.toNat < st2.mid.pbL.length := by
    rw [st2.mid.hpb]; have := hL.phases_best; omega
  have hov_pb : (ov.setWidth 64).toNat < st2.mid.pbL.length := by rwa [bv32_setWidth64_toNat]
  have hnv_wb : st2.nv.toNat < st2.mid.wbL.length := by
    rw [st2.mid.hwb]; have := hL.walk_best; omega
  have hov_wb : (ov.setWidth 64).toNat < st2.mid.wbL.length := by rwa [bv32_setWidth64_toNat]
  have hnv_sc : (st2.nv * 8#64).toNat / 8 < st2.mid.scL.length := by
    rw [hnv8_div, st2.mid.hsc]; have := hL.score; omega
  have hov_sc : (ov.setWidth 64 * 8#64).toNat / 8 < st2.mid.scL.length := by
    rwa [hov8_div, bv32_setWidth64_toNat]
  have hnv_qs : (st2.nv * 4#64).toNat / 4 < st2.mid.qsL.length := by
    rw [hnv4_div, st2.mid.hqs]; have := hL.q_stamp; omega
  have hov_qs : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.qsL.length := by
    rwa [hov4_div, bv32_setWidth64_toNat]
  have hnv_ps : (st2.nv * 4#64).toNat / 4 < st2.mid.posL.length := by
    rw [hnv4_div, st2.mid.hpos]; have := hL.pos; omega
  have hget {α : Type} {xs0 xs : List α} {i0 : Nat} (i1 : Nat) (d : α) (hi0 : i0 < xs.length)
      (ht : xs[i1]? = xs0[i1]?) (heq : i0 = i1) : xs[i0]'hi0 = xs0[i1]?.getD d := by
    have h1 := (List.getElem?_eq_getElem hi0).symm.trans
      ((congrArg (fun k => xs[k]?) heq).trans ht)
    rw [← h1, Option.getD_some]
  focus_vars [.values, .level, .reason] at hm_fl
  unfold varsLoop2RegSub
  sym =>
    fsteps_nogrp
    ftactic => rename_i m_v0 v0L hv0L hlen_v0 _ m_v1 v1L hv1L hlen_v1 hm_v1
    fjoin_same
    · ftactic => rename_i _ n_un'
      fsteps_nogrp
      ftactic =>
        rename_i m_lv lvL hlvL hlen_lv hm_lv
        unfocus_vars at hm_lv
        let vBeforeRsn := (((midVals vs st2.mid).set .flags fl1).set .values v1L).set .level lvL
      fjoin0 (fun mR => ∃ stR : VarsLoop2RsnSt vs st2.nv.toNat old_cv.toNat,
        (R_hdr ⋆ Ws.At (varsLens h) (vBeforeRsn.set .reason stR.rsnL)) mR)
      · ftactic =>
          rename_i _ mR stR hmR
          focus_vars [.phases, .phases_target, .phases_best, .walk_best, .score, .q_stamp, .pos]
            at hmR
        fsteps_nogrp
        ftactic =>
          rename_i m_ph phL hphL hlen_ph _ m_pt ptL hptL hlen_pt _ m_pb pbL hpbL hlen_pb hm_pb
        fjoin_same
        · ftactic => rename_i _ tgt'
          fjoin_same
          · ftactic => rename_i _ bst'
            fsteps_nogrp
            ftactic =>
              rename_i m_wb wbL hwbL hlen_wb _ m_sc scL hscL hlen_sc _ m_qs qsL hqsL
                hlen_qs _ m_ps psL hpsL hlen_ps hm_ps
              unfocus_vars at hm_ps
              have hv0_eq : v0L = st2.mid.valsL.set (2 * st2.nv.toNat)
                  (vs.values[2 * ov.toNat]?.getD 0#8) := by
                rw [hv0L, hget (2 * ov.toNat) 0#8 _ (st2.htail_vals (2 * ov.toNat) (by omega)) rfl]
              have hv1_eq : v1L = v0L.set (2 * st2.nv.toNat + 1)
                  (vs.values[2 * ov.toNat + 1]?.getD 0#8) := by
                have hv1' := hget (2 * ov.toNat + 1) 0#8 hov_v1_nat
                  (st2.htail_vals (2 * ov.toNat + 1) (by omega))
                  (by rw [vars_shl1_or1_nat hov_63, bv32_setWidth64_toNat])
                rw [hv1L, hv1']; congr 1; exact vars_shl1_or1_nat hnv_63
              have hlv_eq : lvL = st2.mid.levelL.set st2.nv.toNat
                  (vs.level[ov.toNat]?.getD 0#32) := by
                rw [hlvL, hget ov.toNat 0#32 _ (st2.htail_lvl _ hnv_le_ov) rfl]
              have hph_eq : phL = st2.mid.phL.set st2.nv.toNat
                  (vs.phases[ov.toNat]?.getD 0#8) := by
                rw [hphL, hget ov.toNat 0#8 _ (st2.htail_ph _ hnv_le_ov) rfl]
              have hpt_eq : ptL = st2.mid.ptL.set st2.nv.toNat
                  (vs.phases_target[ov.toNat]?.getD 0#8) := by
                rw [hptL, hget ov.toNat 0#8 _ (st2.htail_pt _ hnv_le_ov) rfl]
              have hpb_eq : pbL = st2.mid.pbL.set st2.nv.toNat
                  (vs.phases_best[ov.toNat]?.getD 0#8) := by
                rw [hpbL, hget ov.toNat 0#8 _ (st2.htail_pb _ hnv_le_ov) rfl]
              have hwb_eq : wbL = st2.mid.wbL.set st2.nv.toNat
                  (vs.walk_best[ov.toNat]?.getD 0#8) := by
                rw [hwbL, hget ov.toNat 0#8 _ (st2.htail_wb _ hnv_le_ov) rfl]
              have hsc_eq : scL = st2.mid.scL.set st2.nv.toNat
                  (vs.score[ov.toNat]?.getD 0#64) := by
                rw [hscL, hget ov.toNat 0#64 _ (st2.htail_sc _ hnv_le_ov) rfl]
              have hqs_eq : qsL = st2.mid.qsL.set st2.nv.toNat
                  (vs.q_stamp[ov.toNat]?.getD 0#32) := by
                rw [hqsL, hget ov.toNat 0#32 _ (st2.htail_qs _ hnv_le_ov) rfl]
              let stB := vars_loop2_reg_body (qpL := st2.mid.qpL) (qnL := st2.mid.qnL)
                st2 stR tgt' bst' n_un' hwk hv0_eq hv1_eq hfl1_eq hlv_eq hph_eq hpt_eq
                hpb_eq hwb_eq hsc_eq hqs_eq hlen_v0 hlen_v1 hlen_fl1 hlen_lv hlen_ph
                hlen_pt hlen_pb hlen_wb hlen_sc hlen_qs rfl rfl hlen_ps
                (by rw [st2.mid.hvals, hL.values]; omega)
                (by rw [hlen_v0, st2.mid.hvals, hL.values]; omega)
                (by rw [st2.mid.hlevel]; have := hL.level; omega)
                (by rw [hL.values]; omega) (by rw [hL.values]; omega)
                (by have := hL.level; omega)
              rw [varsWs_congr (v2 := midVals vs stB.mid)] at hm_ps
              exact hJ_b stB m_ps (sep_comm_mem hm_ps)
          · fsteps_nogrp
        · fsteps_nogrp
      · ftactic =>
          rename_i J_rsn hJ_rsn
          have hm_rsn : (R_hdr ⋆ Ws.At (varsLens h) vBeforeRsn) m_lv := by
            rw [varsWs_congr (v2 := vBeforeRsn)] at hm_lv
            exact sep_comm_mem hm_lv
          refine vars_loopA_reg_rsn_wp Γ Q X h vs vBeforeRsn R_hdr st2.nv old_cv ov _ _
            m_lv J_rsn hmax_bd' hold_le hL rfl st2.mid.hreason (hlen_lv.trans st2.mid.hlevel)
            hwk hnv_le_ov hov_lt_old
            (hget (2 * ov.toNat) 0#8 _ (st2.htail_vals (2 * ov.toNat) (by omega)) rfl)
            (hget ov.toNat 0xFFFFFFFF#32 _ (st2.htail_rsn ov.toNat hnv_le_ov) rfl)
            ?_ st2.htail_rsn st2.hrsn hm_rsn
            (fun stR m' hm' => hJ_rsn m' ⟨stR, hm'⟩)
          dsimp only [vBeforeRsn, ArrVals.set]
          have hnv_val : st2.mid.levelL[ov.toNat]'hov_lv' = vs.level[ov.toNat]?.getD 0#32 := by
            have h1 := (List.getElem?_eq_getElem hov_lv').symm.trans
              (st2.htail_lvl ov.toNat hnv_le_ov)
            rw [← h1, Option.getD_some]
          have hlvL' : lvL = st2.mid.levelL.set st2.nv.toNat
              (st2.mid.levelL[ov.toNat]'hov_lv') := by
            rw [hlvL]
          by_cases heq : st2.nv.toNat = ov.toNat
          · have h_set : (st2.mid.levelL.set st2.nv.toNat
                (st2.mid.levelL[ov.toNat]'hov_lv'))[ov.toNat]? =
                some (vs.level[ov.toNat]?.getD 0#32) := by
              rw [heq, List.getElem?_set_self hov_lv', hnv_val]
            have hov_orig : ov.toNat < vs.level.length := by have := hL.level; omega
            rw [hlvL', h_set, List.getElem?_eq_getElem hov_orig, Option.getD_some]
          · rw [hlvL', List.getElem?_set_ne heq]; exact st2.htail_lvl ov.toNat hnv_le_ov
    · fsteps_nogrp

private theorem vars_loop3_step_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat) (R_hdr : Mem 64 → Prop) (m3 : Mem 64)
    (J3 : Cont [i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hv_lt : st3.v.toNat < old_cv.toNat)
    (hm3 : (R_hdr ⋆ Ws.At (varsLens h) (midVals vs st3.mid)) m3)
    (hJ3 : ∀ (st3' : VarsLoop3St vs ncv.toNat old_cv.toNat) (m' : Mem 64),
      st3'.v = st3.v + 1#64 →
      old_cv.toNat - st3'.v.toNat < old_cv.toNat - st3.v.toNat →
      (R_hdr ⋆ Ws.At (varsLens h) (midVals vs st3'.mid)) m' → J3 (st3'.v, ()) m') :
    wp Γ Q X
      (varsLoop3StepSub h.values h.flags h.level h.reason h.phases h.phases_target
        h.phases_best h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos (J3, ()) st3.v) m3 := by
  have hv_63 : st3.v.toNat < 2 ^ 63 := by omega
  obtain ⟨hv4_div, _, hv8_div, _⟩ := vars_mul48_bd st3.v (by omega)
  have hv_v0 : (st3.v <<< 1#64).toNat < st3.mid.valsL.length := by
    rw [bv64_shl1_bv_toNat (by omega), st3.mid.hvals, hL.values]; omega
  have hv_v1 : ((st3.v <<< 1#64) ||| 1#64).toNat < st3.mid.valsL.length := by
    rw [vars_shl1_or1 hv_63, st3.mid.hvals, hL.values]; omega
  have hv_fl : (st3.v * 4#64).toNat / 4 < st3.mid.flagsL.length := by
    rw [hv4_div, st3.mid.hflags]; have := hL.flags; omega
  have hv_lv : (st3.v * 4#64).toNat / 4 < st3.mid.levelL.length := by
    rw [hv4_div, st3.mid.hlevel]; have := hL.level; omega
  have hv_rs : (st3.v * 4#64).toNat / 4 < st3.mid.reasonL.length := by
    rw [hv4_div, st3.mid.hreason]; have := hL.reason; omega
  have hv_sc : (st3.v * 8#64).toNat / 8 < st3.mid.scL.length := by
    rw [hv8_div, st3.mid.hsc]; have := hL.score; omega
  have hv_ph : st3.v.toNat < st3.mid.phL.length := by rw [st3.mid.hph]; have := hL.phases; omega
  have hv_pt : st3.v.toNat < st3.mid.ptL.length := by
    rw [st3.mid.hpt]; have := hL.phases_target; omega
  have hv_pb : st3.v.toNat < st3.mid.pbL.length := by
    rw [st3.mid.hpb]; have := hL.phases_best; omega
  have hv_wb : st3.v.toNat < st3.mid.wbL.length := by rw [st3.mid.hwb]; have := hL.walk_best; omega
  have hv_qs : (st3.v * 4#64).toNat / 4 < st3.mid.qsL.length := by
    rw [hv4_div, st3.mid.hqs]; have := hL.q_stamp; omega
  have hv_qp : (st3.v * 4#64).toNat / 4 < st3.mid.qpL.length := by
    rw [hv4_div, st3.mid.hqp]; have := hL.q_prev; omega
  have hv_qn : (st3.v * 4#64).toNat / 4 < st3.mid.qnL.length := by
    rw [hv4_div, st3.mid.hqn]; have := hL.q_next; omega
  have hv_ps : (st3.v * 4#64).toNat / 4 < st3.mid.posL.length := by
    rw [hv4_div, st3.mid.hpos]; have := hL.pos; omega
  have hv1_eq : (st3.v + 1#64).toNat = st3.v.toNat + 1 := Common.bv64_add1_toNat (by omega)
  focus_vars [.values, .flags, .level, .reason, .score, .phases,
    .phases_target, .phases_best, .walk_best, .q_stamp, .q_prev, .q_next, .pos] at hm3
  unfold varsLoop3StepSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ v0L hv0L hlen_v0 _ _ v1L hv1L hlen_v1 _ _ fl1 _ hlen_fl _ _ lv1 hlv1
        hlen_lv _ _ rs1 hrs1 hlen_rs _ _ sc1 _ hlen_sc _ _ ph1 _ hlen_ph _ _ pt1 _ hlen_pt
        _ _ pb1 _ hlen_pb _ _ wb1 _ hlen_wb _ _ qs1 _ hlen_qs _ _ qp1 _ hlen_qp _ _ qn1 _
        hlen_qn _ m_ps ps1 _ hlen_ps hm_ps
      unfocus_vars at hm_ps
      let st3' := vars_loop3_step st3 hv_lt (by omega) hv0L
        (by rw [hv1L]; congr 1; exact vars_shl1_or1_nat hv_63)
        hlv1 hrs1 hlen_v0 hlen_v1 hlen_fl hlen_lv hlen_rs hlen_sc hlen_ph hlen_pt hlen_pb
        hlen_wb hlen_qs hlen_qp hlen_qn hlen_ps
      rw [varsWs_congr (v2 := midVals vs st3'.mid)] at hm_ps
      exact hJ3 st3' m_ps rfl (by dsimp only [st3', vars_loop3_step]; rw [hv1_eq]; omega)
        (sep_comm_mem hm_ps)

private theorem vars_loop3_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (mid0 : VarsMidSt vs) (ncv old_cv : BitVec 64)
    (R_hdr : Mem 64 → Prop) (m0 : Mem 64) (k_exit : Expr Val Cont [])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hvl0 : VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level mid0.valsL mid0.levelL)
    (hrsn0 : VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
      vs.reason mid0.reasonL)
    (hm0 : (R_hdr ⋆ Ws.At (varsLens h) (midVals vs mid0)) m0)
    (hExit : ∀ (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat) (m' : Mem 64),
      ¬ st3.v.toNat < old_cv.toNat →
      (R_hdr ⋆ Ws.At (varsLens h) (midVals vs st3.mid)) m' → wp Γ Q X k_exit m') :
    wp Γ Q X
      (varsLoop3Sub old_cv ncv h.values h.flags h.level h.reason h.phases h.phases_target
        h.phases_best h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos k_exit) m0 := by
  unfold varsLoop3Sub
  sym =>
    floop_inv
      (inv := fun (v, ()) m3 => ∃ st3 : VarsLoop3St vs ncv.toNat old_cv.toNat, st3.v = v ∧
        (R_hdr ⋆ Ws.At (varsLens h) (midVals vs st3.mid)) m3)
      (μ := fun (v, ()) => old_cv.toNat - v.toNat)
    · fjump
      ftactic => exact ⟨⟨ncv, mid0, Nat.le_refl _, hncv_le, hvl0, hrsn0⟩, rfl, hm0⟩
    · ftactic =>
        rename_i J3 m3 hstep3 st3 hv_eq hm3
        subst hv_eq
      fstep; fstep
      · ftactic =>
          exact vars_loop3_step_wp Γ Q X h vs st3 R_hdr m3 J3 hmax_bd' hold_le hL hc hm3
            fun st3' m' hv' hdec hm' => hstep3 (st3'.v, ()) m' hdec ⟨st3', rfl, hm'⟩
      · ftactic => exact hExit st3 m3 hc hm3

private theorem vars_fdec_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (mid : VarsMidSt vs) (hp old_cv ncv : BitVec 64)
    (ft1 fd1 trlL tposL : List (BitVec 32)) (R_cl : Mem 64 → Prop) (mT : Mem 64) (J_cl : Cont [])
    (hne0 : h.cur_level ≠ 0#64) (hmax_bd32 : h.max_vars.toNat < 2 ^ 31)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hfd1_eq : fd1 = vs.frame_dec.set 0 0xFFFFFFFF#32)
    (hlen_fd : fd1.length = vs.frame_dec.length)
    (htrl_len : trlL.length = vs.trail.length) (htpos_len : tposL.length = vs.trail_pos.length)
    (hpos2 : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
      let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
      dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (htrl_ok : ∀ i < h.trail_end.toNat,
      let tl := (vs.trail[i]?.getD 0#32).toNat
      let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      trlL[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧ ((∀ j, i < j → j < h.trail_end.toNat →
        (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
        (tposL[mv]?.getD 0#32).toNat = i))
    (hmT : ((Eq (h.toBytes.At hp) ⋆
      Ws.At (varsLens h) (mid.apply vs trlL tposL ft1 fd1 vs.glue_used)) ⋆ R_cl) mT)
    (hJ_cl : ∀ (st : VarsCurLvlOut h ncv vs) (m' : Mem 64),
      ((Eq ({ h with trail_end := st.trl_end', propagated := st.prop' }.toBytes.At hp) ⋆
        Ws.At (varsLens h) (mid.apply vs st.trlL st.tposL ft1 st.fdecL vs.glue_used)) ⋆ R_cl) m' →
      J_cl () m') :
    wp Γ Q X (varsFdecLoopSub hp h.frame_dec h.work_stk1 (J_cl, ())) mT := by
  unfold varsFdecLoopSub
  sym =>
    floop_inv
      (inv := fun (li, ()) mF => ∃ stF : VarsFdecSt fd1 vs.work_stk1 h.cur_level.toNat,
        stF.li = li ∧
        ((Eq (h.toBytes.At hp) ⋆
          Ws.At (varsLens h) (mid.apply vs trlL tposL ft1 stF.fdecL vs.glue_used)) ⋆ R_cl) mF)
      (μ := fun (li, ()) => h.cur_level.toNat + 1 - li.toNat)
    · fjump
      ftactic =>
        exact ⟨⟨1#64, fd1, by decide, by change 1 ≤ _; omega, rfl, fun _ _ => rfl,
          fun _ _ h2 => absurd h2 (by change ¬ _ < 1; omega)⟩, rfl, hmT⟩
    · ftactic =>
        rename_i JF mF hstepF stF hli_eq hmF
        subst hli_eq
      fsteps_nogrp
      · ftactic =>
          have hli_le : stF.li.toNat ≤ h.cur_level.toNat := hc
          obtain ⟨hm4f1, _, _⟩ := vars_mul48_bd stF.li (by omega)
          have hli_fd : (stF.li * 4#64).toNat / 4 < stF.fdecL.length := by
            rw [hm4f1, stF.hfdec, hlen_fd]; have := hL.frame_dec; omega
          have hli_fd' : stF.li.toNat < stF.fdecL.length := by rwa [← hm4f1]
          have hfd1_ne : fd1[stF.li.toNat]? = vs.frame_dec[stF.li.toNat]? :=
            (congrArg (fun l => l[stF.li.toNat]?) hfd1_eq).trans
              (List.getElem?_set_ne (by have := stF.hli; omega))
          have hdl_eq : stF.fdecL[stF.li.toNat]'hli_fd' =
              vs.frame_dec[stF.li.toNat]?.getD 0#32 := by
            rw [← (List.getElem?_eq_getElem hli_fd').symm.trans
              ((stF.htail stF.li.toNat (Nat.le_refl _)).trans hfd1_ne), Option.getD_some]
          obtain ⟨hpre1, hpre2⟩ := hpos2 stF.li.toNat stF.hli hli_le
          have hm4dl := (vars_mul48_bd
            ((stF.fdecL[stF.li.toNat]'hli_fd' >>> (1 : Nat)).setWidth 64)
            (by rw [bv32_setWidth64_toNat, bv32_shr1_toNat, hdl_eq]; omega)).1
          have hwk_bd : ((stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd >>> (1 : Nat)).setWidth 64 *
              4#64).toNat / 4 < vs.work_stk1.length := by
            have heq_f : stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd =
                stF.fdecL[stF.li.toNat]'hli_fd' := by congr 1
            rw [heq_f, hm4dl, bv32_setWidth64_toNat, bv32_shr1_toNat, hdl_eq]
            have := hL.work_stk1; omega
          have hli1_eq : (stF.li + 1#64).toNat = stF.li.toNat + 1 :=
            Common.bv64_add1_toNat (by omega)
          focus_vars [.frame_dec, .work_stk1] at hmF
        fsteps_nogrp
        · ftactic => erw [hli1_eq]; omega
        · ftactic =>
            rename_i m_fd' fd' hfd' hlen_fd' hm_fd'
            unfocus_vars at hm_fd'
            let dl_r := stF.fdecL[stF.li.toNat]'hli_fd'
            have hwk_s : dl_r.toNat / 2 < vs.work_stk1.length := by
              dsimp only [dl_r]; rw [hdl_eq]; have := hL.work_stk1; omega
            let mv_s := vs.work_stk1[dl_r.toNat / 2]'hwk_s
            have hmv_s : mv_s = vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat /
                2]?.getD 0xFFFFFFFF#32 := by
              have hidx : dl_r.toNat / 2 =
                  (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2 := by
                dsimp only [dl_r]; rw [hdl_eq]
              rw [← (List.getElem?_eq_getElem hwk_s).symm.trans
                (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
            let ml := BitVec.ofNat 32
              (2 * (vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2]?.getD
                0xFFFFFFFF#32).toNat + (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat % 2)
            have hml_eq : (mv_s <<< (1 : Nat)) ||| (dl_r &&& 1#32) = ml := by
              dsimp only [ml, dl_r]
              rw [vars_bv32_remap_eq _ _ (by rw [hmv_s]; omega), hmv_s, hdl_eq]
            have hfd'' : fd' = stF.fdecL.set stF.li.toNat ml := by
              rw [hfd', ← hml_eq]
            rw [varsWs_congr (v2 := mid.apply vs trlL tposL ft1 fd' vs.glue_used)] at hm_fd'
            refine ⟨⟨stF.li + 1#64, fd', by rw [hli1_eq]; omega, by rw [hli1_eq]; omega,
              hlen_fd'.trans stF.hfdec,
              fun k hk => by
                rw [hli1_eq] at hk; rw [hfd'', List.getElem?_set_ne (by omega)]
                exact stF.htail k (by omega),
              by rw [hli1_eq, hfd'']
                 exact vars_fdec_step hli_fd' (by dsimp only [ml]; rw [hfd1_ne]) stF.hok⟩,
              rfl, vars_unfocus_cl hm_fd'⟩
      · ftactic =>
          have hli_gt : h.cur_level.toNat + 1 ≤ stF.li.toNat := by have := stF.hli_le; omega
          have hfd_ok : FrameDecOk { h with cur_vars := ncv } stF.fdecL := by
            intro L hL1 hL2; dsimp only at hL2; have hfd1_L : fd1[L]? = vs.frame_dec[L]? :=
              (congrArg (fun l => l[L]?) hfd1_eq).trans (List.getElem?_set_ne (by omega))
            have h1 := stF.hok L hL1 (by omega); dsimp only at h1; rw [hfd1_L] at h1
            have hmvl := (hpos2 L hL1 hL2).2
            rw [h1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            change _ < 2 * ncv.toNat; omega
          have hfd_remap : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
              let dl := (vs.frame_dec[L]?.getD 0#32).toNat
              let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
              stF.fdecL[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)) := by
            intro L h1 h2; have hfd1_L : fd1[L]? = vs.frame_dec[L]? :=
              (congrArg (fun l => l[L]?) hfd1_eq).trans (List.getElem?_set_ne (by omega))
            have h_ := stF.hok L h1 (by omega); dsimp only at h_ ⊢; rwa [hfd1_L] at h_
          exact hJ_cl ⟨trlL, tposL, stF.fdecL, h.trail_end, h.propagated, htrl_len, htpos_len,
            stF.hfdec.trans hlen_fd, by simp [hne0], by simp [hne0], fun he => absurd he hne0,
            hfd_ok, fun _ => ⟨htrl_ok, hfd_remap⟩⟩ mF (by simpa [hne0] using hmF)

private theorem vars_trail_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (mid : VarsMidSt vs) (hp old_cv ncv : BitVec 64)
    (ft1 fd1 : List (BitVec 32)) (R_cl : Mem 64 → Prop) (m0 : Mem 64)
    (k_exit : Expr Val Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs)
    (hpos1 : ∀ i < h.trail_end.toNat,
      let v := (vs.trail[i]?.getD 0#32).toNat / 2
      v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm0 : ((Eq (h.toBytes.At hp) ⋆
      Ws.At (varsLens h) (mid.apply vs vs.trail vs.trail_pos ft1 fd1 vs.glue_used)) ⋆ R_cl) m0)
    (hExit : ∀ (stT : VarsTrailSt vs.trail vs.trail_pos vs.work_stk1 h.trail_end.toNat ncv.toNat)
        (mT : Mem 64),
      ¬ stT.ti.toNat < h.trail_end.toNat →
      ((Eq (h.toBytes.At hp) ⋆
        Ws.At (varsLens h) (mid.apply vs stT.trlL stT.tposL ft1 fd1 vs.glue_used)) ⋆ R_cl) mT →
      wp Γ Q X k_exit mT) :
    wp Γ Q X (varsTrailSliceSub hp h.work_stk1 h.trail h.trail_pos k_exit) m0 := by
  unfold varsTrailSliceSub
  sym =>
    floop_inv
      (inv := fun (ti, ()) mT =>
        ∃ stT : VarsTrailSt vs.trail vs.trail_pos vs.work_stk1 h.trail_end.toNat ncv.toNat,
          stT.ti = ti ∧
          ((Eq (h.toBytes.At hp) ⋆
            Ws.At (varsLens h) (mid.apply vs stT.trlL stT.tposL ft1 fd1 vs.glue_used)) ⋆ R_cl) mT)
      (μ := fun (ti, ()) => h.trail_end.toNat - ti.toNat)
    · fjump
      ftactic =>
        exact ⟨⟨0#64, vs.trail, vs.trail_pos, Nat.zero_le _, rfl, rfl, fun _ _ => rfl,
          fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, rfl, hm0⟩
    · ftactic =>
        rename_i JT mT hstepT stT hti_eq hmT
        subst hti_eq
      fsteps_nogrp
      · ftactic =>
          have hti_lt : stT.ti.toNat < h.trail_end.toNat := hc
          have hm4t := (vars_mul48_bd stT.ti (by omega)).1
          have hti_trl : (stT.ti * 4#64).toNat / 4 < stT.trlL.length := by
            rw [hm4t, stT.htrl]; have := hL.trail; omega
          have hti_trl' : stT.ti.toNat < stT.trlL.length := by rwa [← hm4t]
          have htl_eq : stT.trlL[stT.ti.toNat]'hti_trl' = vs.trail[stT.ti.toNat]?.getD 0#32 := by
            rw [← (List.getElem?_eq_getElem hti_trl').symm.trans
              (stT.htail stT.ti.toNat (Nat.le_refl _)), Option.getD_some]
          have hpre := hpos1 stT.ti.toNat hti_lt
          have hm4tl := (vars_mul48_bd
            ((stT.trlL[stT.ti.toNat]'hti_trl' >>> (1 : Nat)).setWidth 64)
            (by rw [bv32_setWidth64_toNat, bv32_shr1_toNat, htl_eq]; omega)).1
          have heq_t : stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl =
              stT.trlL[stT.ti.toNat]'hti_trl' := by congr 1
          have hwk_bd : ((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>> (1 : Nat)).setWidth 64 *
              4#64).toNat / 4 < vs.work_stk1.length := by
            rw [heq_t, hm4tl, bv32_setWidth64_toNat, bv32_shr1_toNat, htl_eq]
            have := hL.work_stk1; omega
          have hwk_s : (stT.trlL[stT.ti.toNat]'hti_trl').toNat / 2 < vs.work_stk1.length := by
            rw [htl_eq]; have := hL.work_stk1; omega
          have hmv_eq0 : vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>>
              (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd =
              vs.work_stk1[(stT.trlL[stT.ti.toNat]'hti_trl').toNat / 2]'hwk_s := by
            congr 1; rw [heq_t, hm4tl, bv32_setWidth64_toNat, bv32_shr1_toNat]
          have hmv_s : vs.work_stk1[(stT.trlL[stT.ti.toNat]'hti_trl').toNat / 2]'hwk_s =
              vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
            have hidx : (stT.trlL[stT.ti.toNat]'hti_trl').toNat / 2 =
                (vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2 := by rw [htl_eq]
            rw [← (List.getElem?_eq_getElem hwk_s).symm.trans
              (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
          have hmv_lt_ncv : (vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>>
              (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd).toNat < ncv.toNat := by
            rw [hmv_eq0, hmv_s]; exact hpre.2
          have hm4mv := (vars_mul48_bd
            (BitVec.setWidth 64 (vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>>
              (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd))
            (by rw [bv32_setWidth64_toNat]; omega)).1
          have hmv_tp : (BitVec.setWidth 64 (vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat /
              4]'hti_trl >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd) * 4#64).toNat /
              4 < stT.tposL.length := by
            rw [hm4mv, bv32_setWidth64_toNat, stT.htpos]; have := hL.trail_pos; omega
          have hti1_eq : (stT.ti + 1#64).toNat = stT.ti.toNat + 1 :=
            Common.bv64_add1_toNat (by omega)
          focus_vars [.trail, .trail_pos, .work_stk1] at hmT
        fsteps_nogrp
        · ftactic => erw [hti1_eq]; omega
        · ftactic =>
            rename_i _ trl1 htrl1 hlen_trl _ m_tp tpos1 htpos1 hlen_tp hm_tp
            unfocus_vars at hm_tp
            let ml := BitVec.ofNat 32
              (2 * (vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                0xFFFFFFFF#32).toNat + (vs.trail[stT.ti.toNat]?.getD 0#32).toNat % 2)
            have hml_eq :
                (vs.work_stk1[(stT.trlL[stT.ti.toNat]'hti_trl').toNat / 2]'hwk_s <<< (1 : Nat)) |||
                  (stT.trlL[stT.ti.toNat]'hti_trl' &&& 1#32) = ml := by
              dsimp only [ml]
              rw [vars_bv32_remap_eq _ _ (by rw [hmv_s]; omega), hmv_s, htl_eq]
            have htrl1' : trl1 = stT.trlL.set stT.ti.toNat ml := by rw [htrl1, ← hml_eq]
            have htpos1' : tpos1 = stT.tposL.set
                (vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32).toNat (stT.ti.setWidth 32) := by
              rw [htpos1, ← hmv_s]
            rw [varsWs_congr (v2 := mid.apply vs trl1 tpos1 ft1 fd1 vs.glue_used)] at hm_tp
            refine ⟨⟨stT.ti + 1#64, trl1, tpos1, by rw [hti1_eq]; omega,
              hlen_trl.trans stT.htrl, hlen_tp.trans stT.htpos,
              fun k hk => by
                rw [hti1_eq] at hk; rw [htrl1', List.getElem?_set_ne (by omega)]
                exact stT.htail k (by omega),
              by rw [hti1_eq, htrl1', htpos1']
                 exact vars_trail_step
                   (mv := vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                     0xFFFFFFFF#32)
                   hti_trl'
                   (by rw [stT.htpos]; have := hL.trail_pos
                       have := (hpos1 stT.ti.toNat hti_lt).2; omega)
                   (by omega) rfl rfl stT.hok⟩,
              rfl, vars_unfocus_cl hm_tp⟩
      · ftactic => exact hExit stT mT hc hmT

private theorem vars_cur_lvl_pos_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (mid : VarsMidSt vs) (hp old_cv ncv : BitVec 64)
    (ft1 fd1 : List (BitVec 32)) (R : Mem 64 → Prop) (m0 : Mem 64) (J_cl : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat) (hpos : 0 < h.cur_level.toNat)
    (hL : VarsArrLens h vs) (hfd1_eq : fd1 = vs.frame_dec.set 0 0xFFFFFFFF#32)
    (hlen_fd : fd1.length = vs.frame_dec.length)
    (hpos_pre : (∀ i < h.trail_end.toNat,
        let v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm0 : (Eq (h.toBytes.At hp) ⋆
      Ws.At (varsLens h) (mid.apply vs vs.trail vs.trail_pos ft1 fd1 vs.glue_used) ⋆
      swpSchedRegion h ⋆ R) m0)
    (hJ_cl : ∀ (st : VarsCurLvlOut h ncv vs) (m' : Mem 64),
      (Eq ({ h with trail_end := st.trl_end', propagated := st.prop' }.toBytes.At hp) ⋆
        Ws.At (varsLens h) (mid.apply vs st.trlL st.tposL ft1 st.fdecL vs.glue_used) ⋆
        swpSchedRegion h ⋆ R) m' → J_cl () m') :
    wp Γ Q X (varsCurLvlPosSub hp h.frame_dec h.work_stk1 (J_cl, ())) m0 := by
  have hne0 : h.cur_level ≠ 0#64 := fun he => by rw [he] at hpos; simp at hpos
  have hm_cl := vars_cl_in hm0; clear hm0
  unfold varsCurLvlPosSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine vars_trail_loop_wp Γ Q X h vs mid hp old_cv ncv ft1 fd1 _ m0 _
        hmax_bd32 hold_le hncv_le htrl_le hL hpos_pre.1 hm_cl fun stT mT hc hmT => ?_
      have hti_eq : stT.ti.toNat = h.trail_end.toNat := by have := stT.hti; omega
      exact vars_fdec_loop_wp Γ Q X h vs mid hp old_cv ncv ft1 fd1 stT.trlL stT.tposL _ mT
        J_cl hne0 hmax_bd32 hold_le hncv_le hlvl_le hL hfd1_eq hlen_fd stT.htrl stT.htpos
        hpos_pre.2 (fun i hi => by
          have hti_lt : i < stT.ti.toNat := by omega
          exact ⟨(stT.hok i hti_lt).1, fun huniq => (stT.hok i hti_lt).2 fun j hj1 hj2 =>
            huniq j hj1 (by omega)⟩)
        hmT fun st m' hm' => hJ_cl st m' (vars_cl_out hm')

private theorem vars_swp_step_wp (Γ : Env) (Q : Post []) (X : XPost)
    (old_cv ncv swp_p : BitVec 64) (sq si ovs : BitVec 32) (lim : Nat) (h : FullHdr)
    (sched0 schedL wk1L flL : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m1 : Mem 64)
    (Js3 : Cont [i32]) (_hmax_bd32 : h.max_vars.toNat < 2 ^ 31)
    (hsq_le : sq.toNat ≤ si.toNat) (hsi_lt : si.toNat < lim) (hlim_le : lim ≤ h.max_vars.toNat + 1)
    (hlen : schedL.length = sched0.length)
    (hsch_len : sched0.length = 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8))
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hm1 : (array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
      array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m1)
    (hJs3 : ∀ sqo m3, (sqo.toNat ≤ si.toNat + 1 ∧ ∃ sc3, sc3.length = sched0.length ∧
      (array (t := i32) h.flags flL ⋆
        array (t := i32) swp_p sc3 ⋆ array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m3) →
      Js3 (sqo, ()) m3) :
    wp Γ Q X (varsSwpStepSub old_cv ncv h.flags h.work_stk1 swp_p sq ovs (Js3, ())) m1 := by
  unfold varsSwpStepSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hov_lt : ovs.toNat < old_cv.toNat := hc
        have hm4o := (vars_mul48_bd (ovs.setWidth 64) (by rw [bv32_setWidth64_toNat]; omega)).1
        have hov_wk : (ovs.setWidth 64 * 4#64).toNat / 4 < wk1L.length := by
          rw [hm4o, bv32_setWidth64_toNat]; omega
      fsteps_nogrp
      fjoin (fun (sq4, ()) m4 => sq4.toNat ≤ si.toNat + 1 ∧ ∃ sc4, sc4.length = sched0.length ∧
        (array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc4 ⋆
          array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m4)
      · ftactic =>
          rename_i _ m4 hsq4 sc4 hl4 hm4
        fsteps_nogrp
        ftactic => exact ⟨hsq4, sc4, hl4, hm4⟩
      · fsteps_nogrp
        · ftactic =>
            have hm4sq := (vars_mul48_bd (sq.setWidth 64)
              (by rw [bv32_setWidth64_toNat]; omega)).1
            have hsq_sc : (sq.setWidth 64 * 4#64).toNat / 4 < schedL.length := by
              rw [hm4sq, bv32_setWidth64_toNat, hlen, hsch_len]; omega
          fsteps_nogrp
          ftactic =>
            rename_i m_sc sc1 _ hlen_sc hm_sc
            exact ⟨by erw [bv32_add1_toNat (by omega)]; omega,
              sc1, hlen_sc.trans hlen, sep_cast hm_sc (by ac_rfl)⟩
        · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩
        · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩
        · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩
    · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩

private theorem vars_swp_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv ncv swp_p : BitVec 64) (slen : BitVec 32) (h h_cl2 : FullHdr)
    (guL flL sched0 wk1L : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m0 : Mem 64)
    (J_swp : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hgu : 64 ≤ guL.length)
    (hsch_len : sched0.length = 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8))
    (hcap_ge : h.max_vars.toNat + 1 ≤ sched0.length)
    (h_mv : h_cl2.max_vars = h.max_vars)
    (hm_sch : (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
      array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sched0 ⋆
      array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m0)
    (hOut : ∀ (gu' schedL : List (BitVec 32)) (m_gu : Mem 64),
      gu'.length = guL.length → (gu'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      schedL.length = sched0.length →
      (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
        array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
        array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_gu → J_swp () m_gu) :
    wp Γ Q X (varsSwpLoopSub hp old_cv ncv h.flags h.work_stk1 h.glue_used slen (J_swp, ())
      swp_p) m0 := by
  let lim := min slen.toNat (h.max_vars.toNat + 1)
  unfold varsSwpLoopSub
  sym =>
    floop_inv
      (inv := fun (sq, si, ()) m_w => sq.toNat ≤ si.toNat ∧ si.toNat ≤ lim ∧
        ∃ schedL, schedL.length = sched0.length ∧
          (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
            array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
            array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_w)
      (μ := fun (_, si, ()) => lim - si.toNat)
    · fjump
      ftactic => exact ⟨Nat.le_refl _, Nat.zero_le _, sched0, rfl, hm_sch⟩
    · ftactic =>
        rename_i J1 m1 hstep1 hsq_le hsi_le schedL hlen hm1
      fjoin0 (fun m_e =>
        (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
          array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
          array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_e)
      · ftactic =>
          rename_i _ m_e hm_e
          have hgu23_b : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 <
              guL.length := by
            have : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 = 23 := by decide
            omega
        fsteps_nogrp
        ftactic =>
          rename_i m_gu gu' hgu' hlen_gu hm_gu
          have hgu23_v : (gu'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
            rw [hgu']; simp only [List.getElem?_set_self (show 23 < guL.length by omega),
              Option.getD_some]; omega
          exact hOut gu' schedL m_gu hlen_gu hgu23_v hlen (vars_sep_swp_gu hm_gu)
      · fsteps_nogrp
        · ftactic =>
            have hsi_sl : si.toNat < slen.toNat := by assumption
            have hsi_mv : si.toNat ≤ h.max_vars.toNat := by rw [h_mv] at hc; exact hc
            have hsi_lt : si.toNat < lim := by dsimp only [lim]; omega
            have hm4s := (vars_mul48_bd (si.setWidth 64) (by rw [bv32_setWidth64_toNat]; omega)).1
            have hsi_sc : (si.setWidth 64 * 4#64).toNat / 4 < schedL.length := by
              rw [hm4s, bv32_setWidth64_toNat, hlen]; omega
            have hsi1_nat : (si + 1#32).toNat = si.toNat + 1 := bv32_add1_toNat (by omega)
          fsteps_nogrp
          fjoin (fun (sqo, ()) m3 => sqo.toNat ≤ si.toNat + 1 ∧
            ∃ sc3, sc3.length = sched0.length ∧
              (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
                array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc3 ⋆
                array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m3)
          · ftactic =>
              rename_i _ m3 hsq3 sc3 hlen3 hm3
            fsteps_nogrp
            · ftactic => erw [hsi1_nat]; omega
            · ftactic => exact ⟨by erw [hsi1_nat]; exact hsq3, by erw [hsi1_nat]; omega,
                sc3, hlen3, hm3⟩
          · ftactic =>
              rename_i J3 hJ3
              exact vars_swp_step_wp Γ Q X old_cv ncv swp_p sq si _ lim h
                sched0 schedL wk1L flL _ m1 J3 hmax_bd32
                hsq_le hsi_lt (Nat.min_le_right _ _) hlen hsch_len hwk1 hfl
                hold_le hncv_le (vars_sep_swp_step_in hm1)
                (fun sqo m3 ⟨hq, sc3, hl, hm3⟩ =>
                  hJ3 (sqo, ()) m3 ⟨hq, sc3, hl, vars_sep_swp_step_out hm3⟩)
        · ftactic => exact hm1
        · ftactic => exact hm1

private theorem vars_swp_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv ncv : BitVec 64) (slen : BitVec 32) (h h_cl2 : FullHdr) (vEnd : ArrVals)
    (R : Mem 64 → Prop) (m0 : Mem 64) (J_swp : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ vEnd.work_stk1.length)
    (hfl : h.max_vars.toNat ≤ vEnd.flags.length)
    (hgu : 64 ≤ vEnd.glue_used.length) (hslen : vEnd.glue_used[23]? = some slen)
    (h_mv : h_cl2.max_vars = h.max_vars) (h_ar : h_cl2.arena = h.arena)
    (hm0 : (Eq (h_cl2.toBytes.At hp) ⋆ Ws.At (varsLens h) vEnd ⋆ swpSchedRegion h ⋆ R) m0)
    (hJ_swp : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = vEnd.glue_used.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq (h_cl2.toBytes.At hp) ⋆ Ws.At (varsLens h) (vEnd.set .glue_used guL') ⋆
        swpSchedRegion h ⋆ R) m' → J_swp () m') :
    wp Γ Q X (varsSwpSub hp old_cv ncv h.flags h.work_stk1 h.glue_used slen (J_swp, ())) m0 := by
  unfold varsSwpSub
  sym =>
    fsteps_nogrp
    · fsteps_nogrp
      ftactic =>
        rw [h_mv, h_ar]
        let swp_p := h.arena - ((h.max_vars + 1#64) <<< 2 + 7#64 &&& 18446744073709551608#64)
        have hswp_eq : swp_p = h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64) :=
          congrArg (h.arena - ·) (by c0_bv_bit_grind)
        obtain ⟨hcap_ge, _, sched0, hsch_len, hm_sch⟩ :=
          vars_swp_region_open hmax_bd' (vars_sep_swp_open hm0)
        rw [← hswp_eq] at hm_sch
        have hm_foc := vars_sep_swp_focus hm_sch; clear hm0 hm_sch
        focus_vars [.glue_used, .flags, .work_stk1] at hm_foc
        refine vars_swp_loop_wp Γ Q X hp old_cv ncv swp_p slen h h_cl2
          vEnd.glue_used vEnd.flags sched0 vEnd.work_stk1 _ m0 J_swp
          hmax_bd32 hold_le hncv_le hwk1 hfl hgu hsch_len (hsch_len.symm ▸ hcap_ge) h_mv
          (vars_sep_swp_init hm_foc) fun gu' schedL m_gu hlen_gu hgu23_v hlen hm_gu => ?_
        have hm_c1 := vars_sep_swp_close1 hm_gu
        rw [hswp_eq] at hm_c1
        have hm_swp := vars_swp_region_close hmax_bd' (hlen.trans hsch_len) hm_c1
        unfocus_vars at hm_swp
        exact hJ_swp gu' m_gu hlen_gu hgu23_v (vars_sep_swp_close2 hm_swp)
    · ftactic =>
        have hslen0 : slen = 0#32 :=
          BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc))
        refine hJ_swp vEnd.glue_used m0 rfl ?_ hm0
        rw [hslen, Option.getD_some, hslen0]; exact Nat.zero_le _

private theorem vars_tail_if_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp ncv tgt bst n_unass qsi' : BitVec 64) (h h1 : FullHdr) (R_tail : Mem 64 → Prop)
    (m0 : Mem 64) (Jt : Cont [])
    (hh1 : h1 = { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
      unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, q_search_idx := qsi'
      target_assigned := tgt, best_assigned := bst, cur_vars := ncv, unassigned := n_unass })
    (hm0 : (Eq (h1.toBytes.At hp) ⋆ R_tail) m0)
    (hJt : ∀ m' : Mem 64,
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆ R_tail) m' →
        Jt () m') :
    wp Γ Q X (varsTailIfSub hp ncv (Jt, ())) m0 := by
  unfold varsTailIfSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hm_b2; subst hh1; dsimp only at hc
        rw [compactVarsUpdHdr_eq_shrink hc]; exact hm_b2
    · ftactic =>
        subst hh1; dsimp only at hc
        rw [compactVarsUpdHdr_eq_keep (by omega)]; exact hm0

private theorem vars_post_cl_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp qsi' old_cv ncv tgt bst n_unass : BitVec 64) (h h_cl : FullHdr) (vEnd : ArrVals)
    (R : Mem 64 → Prop) (m0 : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ vEnd.work_stk1.length)
    (hfl : h.max_vars.toNat ≤ vEnd.flags.length)
    (hgu : 64 ≤ vEnd.glue_used.length)
    (hh_cl : h_cl = { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated })
    (hm0 : (Eq (h_cl.toBytes.At hp) ⋆ Ws.At (varsLens h) vEnd ⋆ swpSchedRegion h ⋆ R) m0)
    (hQ_post : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = vEnd.glue_used.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
        Ws.At (varsLens h) (vEnd.set .glue_used guL') ⋆ swpSchedRegion h ⋆ R) m' → Q () m') :
    wp Γ Q X (varsPostClSub hp old_cv ncv h.flags h.work_stk1 qsi' tgt bst n_unass) m0 := by
  have hgu_eq : h_cl.glue_used = h.glue_used := by rw [hh_cl]
  have hgu_bd : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 <
      vEnd.glue_used.length := by
    have : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 = 23 := by decide
    omega
  focus_vars .glue_used at hm0
  unfold varsPostClSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_ld hm_ld
      unfocus_vars at hm_ld
      let h_cl2 : FullHdr := { h_cl with
        q_search_idx := qsi', unflushed := 0#64, confl_ref := 0xFFFFFFFF#64,
        confl_type := 0#64, target_assigned := tgt, best_assigned := bst }
      have hcl2_eq :
          ((((((h_cl.set_q_search_idx qsi').set_unflushed 0#64).set_confl_ref
            4294967295#64).set_confl_type 0#64).set_target_assigned tgt).set_best_assigned
            bst) = h_cl2 := rfl
      rw [hcl2_eq] at hm_ld
    fjoin0 (fun m_j => ∃ guL' : List (BitVec 32),
      guL'.length = vEnd.glue_used.length ∧
      (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 ∧
      (Eq (h_cl2.toBytes.At hp) ⋆ Ws.At (varsLens h) (vEnd.set .glue_used guL') ⋆
        swpSchedRegion h ⋆ R) m_j)
    · ftactic => rename_i _ m_j guL' hlen_gu hgu23 hm_j
      fsteps_nogrp
      ftactic => rename_i m_u hm_u
      fjoin0 (fun m_r =>
        (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
          Ws.At (varsLens h) (vEnd.set .glue_used guL') ⋆ swpSchedRegion h ⋆ R) m_r)
      · fsteps
        ftactic =>
          rename_i _ m_r hm_r
          exact hQ_post guL' m_r hlen_gu hgu23 hm_r
      · ftactic =>
          rename_i Jr hJr
          have hhdr_eq : ((h_cl2.set_cur_vars ncv).set_unassigned n_unass) =
              { h with
                trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
                propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
                unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64
                q_search_idx := qsi', target_assigned := tgt, best_assigned := bst
                cur_vars := ncv, unassigned := n_unass } := by
            dsimp only [h_cl2]; rw [hh_cl]; rfl
          rw [hhdr_eq] at hm_u
          exact vars_tail_if_wp Γ Q X hp ncv tgt bst n_unass qsi' h _
            (Ws.At (varsLens h) (vEnd.set .glue_used guL') ⋆ (swpSchedRegion h ⋆ R)) m_u Jr rfl
            hm_u (fun m_r hm_r => hJr m_r (vars_sep_hdr_r_to_l hm_r))
    · ftactic =>
        rename_i Js hJs
        rw [hgu_eq]
        exact vars_swp_wp Γ Q X hp old_cv ncv (vEnd.glue_used[23]'(by omega)) h h_cl2 vEnd R
          m_ld Js hmax_bd32 hmax_bd' hold_le hncv_le hwk1 hfl hgu
          (List.getElem?_eq_getElem (by omega))
          (by dsimp only [h_cl2]; rw [hh_cl])
          (by dsimp only [h_cl2]; rw [hh_cl])
          (vars_unfocus_hdr hm_ld)
          (fun guL' m' h1 h2 hm' => hJs m' ⟨guL', h1, h2, hm'⟩)

private theorem vars_after_loop3_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp qsi' old_cv ncv tgt_asg bst_asg n_unass : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat)
    (R : Mem 64 → Prop) (m3 : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hlens : ArrLensOk h compactVarsArrs vs) (hL : VarsArrLens h vs)
    (hpos_pre : 0 < h.cur_level.toNat →
      (∀ i < h.trail_end.toNat,
        let v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm3 : (Eq (h.toBytes.At hp) ⋆ Ws.At (varsLens h) (midVals vs st3.mid) ⋆
      swpSchedRegion h ⋆ R) m3)
    (hQ : ∀ (vs' : ArrVals) (m' : Mem 64),
      let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
      ArrLensOk h' compactVarsArrs vs' →
      vs'.frame_trail = vs.frame_trail.set 0 0#32 →
      (h.cur_level = 0#64 → vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32) →
      FrameDecOk h' vs'.frame_dec →
      VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level vs'.values vs'.level →
      VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
        vs.reason vs'.reason →
      (0 < h.cur_level.toNat →
        (∀ i < h.trail_end.toNat,
          let tl := (vs.trail[i]?.getD 0#32).toNat
          let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
          ((∀ j, i < j → j < h.trail_end.toNat →
            (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
            (vs'.trail_pos[mv]?.getD 0#32).toNat = i)) ∧
        ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
          let dl := (vs.frame_dec[L]?.getD 0#32).toNat
          let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.frame_dec[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2))) →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (varsAfterLoop3Sub hp old_cv ncv h.flags h.frame_trail h.frame_dec h.work_stk1
      qsi' tgt_asg bst_asg n_unass) m3 := by
  have hft0 : 0 < vs.frame_trail.length := hL.frame_trail
  have hfd0 : 0 < vs.frame_dec.length := by have := hL.frame_dec; omega
  focus_vars [.frame_trail, .frame_dec] at hm3
  fbox_ctx hctx := [hQ, hpos_pre, hlens]
  unfold varsAfterLoop3Sub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ ft1 hft1 hlen_ft _ _ fd1 hfd1 hlen_fd hm_fd
      unfocus_vars at hm_fd
      rw [varsWs_congr
        (v2 := st3.mid.apply vs vs.trail vs.trail_pos ft1 fd1 vs.glue_used)] at hm_fd
    fjoin0 (fun m' => ∃ x : VarsCurLvlOut h ncv vs,
      (Eq ({ h with trail_end := x.trl_end', propagated := x.prop' }.toBytes.At hp) ⋆
        Ws.At (varsLens h)
          (st3.mid.apply vs x.trlL x.tposL ft1 x.fdecL vs.glue_used) ⋆
        swpSchedRegion h ⋆ R) m')
    · ftactic =>
        rename_i _ m' x hm'
        funbox_ctx hctx => [hQ, hpos_pre, hlens]
        refine vars_post_cl_wp Γ Q X hp qsi' old_cv ncv tgt_asg bst_asg
          n_unass h { h with trail_end := x.trl_end', propagated := x.prop' }
          (st3.mid.apply vs x.trlL x.tposL ft1 x.fdecL vs.glue_used) R m'
          hmax_bd32 hmax_bd' hold_le hncv_le hL.work_stk1
          (by dsimp only [VarsMidSt.apply]; rw [st3.mid.hflags]; exact hL.flags)
          hL.glue_used (by rw [x.htrl_end_eq, x.hprop_eq]) hm'
          fun guL' m_fin hlen_gu hgu23 hm_fin => ?_
        let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
        have hcompat : CompactCfgCompat h h' := compactVarsUpdHdr_compat (by omega)
        let vs' := st3.mid.apply vs x.trlL x.tposL ft1 x.fdecL guL'
        have hlens' : ArrLensOk h compactVarsArrs vs' :=
          vars_apply_lensOk (mid := st3.mid) hlens x.htrl x.htpos hlen_ft x.hfdec hlen_gu
        have hlens_upd : ArrLensOk h' compactVarsArrs vs' := fun a ha =>
          (hlens' a ha).trans (hcompat.expectedArrLen_eq a).symm
        have hm_upd : (Eq (h'.toBytes.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆
            swpSchedRegion h' ⋆ R) m_fin := by
          rw [varsWs_congr (v2 := vs')] at hm_fin
          rw [ws_eq_varsArrSet, ← vars_arrSet_compactVarsUpdHdr h ncv tgt_asg
            bst_asg n_unass qsi', ← hcompat.swpSchedRegion_eq] at hm_fin
          exact hm_fin
        have hfd_ok_res : FrameDecOk h' vs'.frame_dec := by
          dsimp only [FrameDecOk, h', compactVarsUpdHdr]; split <;> exact x.hfdec_ok
        have hgu_res : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
          rw [hcompat.max_vars_eq]; exact hgu23
        exact hQ vs' m_fin hlens_upd hft1 x.hfdec0 hfd_ok_res st3.hvl st3.hrsn x.htrl_ok rfl rfl
          hgu_res hm_upd
    · ftactic => rename_i J_cl hJ_cl
      fstep; fstep; fstep; fstep
      · ftactic =>
          funbox_ctx hctx => [hQ, hpos_pre, hlens]
          exact vars_cur_lvl_pos_wp Γ Q X h vs st3.mid hp old_cv ncv ft1 fd1 R _ J_cl
            hmax_bd32 hold_le hncv_le htrl_le hlvl_le hc hL hfd1 hlen_fd
            (hpos_pre hc) (vars_unfocus_hdr hm_fd)
            (fun st m' hm' => hJ_cl m' ⟨st, hm'⟩)
      · fsteps_nogrp
        ftactic =>
          rename_i m_cl hm_cl
          have hcl0 : h.cur_level = 0#64 :=
            BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc))
          have hfd_ok : FrameDecOk { h with cur_vars := ncv } fd1 := by
            dsimp only [FrameDecOk]; intro L _ h2
            rw [hcl0] at h2; change L ≤ 0 at h2; omega
          refine ⟨⟨vs.trail, vs.trail_pos, fd1, 0#64, 0#64, rfl, rfl,
            hlen_fd, by simp [hcl0], by simp [hcl0], fun _ => hfd1, hfd_ok,
            fun hpos => absurd hpos (by rw [hcl0]; simp)⟩, ?_⟩
          simp only [hcl0, FullHdr.set_trail_end, FullHdr.set_propagated] at hm_cl ⊢
          exact vars_unfocus_hdr hm_cl

private theorem vars_loop2_mf_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (stMF : VarsMfSt vs ncv.toNat old_cv.toNat)
    (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (fl1 : List (BitVec 32))
    (R_hdr : Mem 64 → Prop) (m_fl : Mem 64) (J_b : Cont [i64, i64, i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hnv_lt : st2.nv.toNat < ncv.toNat) (hnv_eq_mf : st2.nv = stMF.mf_nv)
    (hnv_wk : st2.nv.toNat < vs.work_stk2.length)
    (hov_fl : (vs.work_stk2[st2.nv.toNat]'hnv_wk).toNat < st2.mid.flagsL.length)
    (hfl1 : fl1 = st2.mid.flagsL.set st2.nv.toNat
      (st2.mid.flagsL[(vs.work_stk2[st2.nv.toNat]'hnv_wk).toNat]'hov_fl))
    (hlen_fl1 : fl1.length = st2.mid.flagsL.length)
    (hm_fl : (Ws.At (varsLens h) ((midVals vs st2.mid).set .flags fl1) ⋆ R_hdr) m_fl)
    (hJ_b : ∀ (stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat) (m' : Mem 64),
      (R_hdr ⋆ Ws.At (varsLens h) (midVals vs stB.mid)) m' →
      J_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m') :
    wp Γ Q X
      (varsLoop2MfSub h.values h.level h.reason h.phases h.phases_target h.phases_best
        h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos stMF.mf_val st2.nv
        st2.tgt_asg st2.bst_asg st2.n_unass (J_b, ())) m_fl := by
  rcases stMF.hmf with hff | ⟨_, ov0, hov0_wk, _, hov0_lv, hov0_v, hov0_ne⟩
  · rw [hnv_eq_mf, hff] at hnv_lt
    exact absurd hnv_lt (by have := ncv.isLt; change ¬ (2 ^ 64 - 1) < ncv.toNat; omega)
  obtain ⟨_, _, _, _, hnv_v0, _, hnv_lv, hnv_rs, hnv_ph, hnv_pt, hnv_pb, hnv_wb,
    hnv_sc, hnv_qs, hnv_qp, hnv_qn, hnv_ps⟩ :=
    vars_loop2_bds st2.mid hmax_bd' hold_le hncv_le hL hstk_lt hnv_lt
  have hnv_v1' : ((st2.nv <<< (1 : Nat)) ||| 1#64).toNat < st2.mid.valsL.length := by
    rw [vars_shl1_or1_nat (by omega), st2.mid.hvals, hL.values]; omega
  focus_vars [.values, .level, .reason, .phases, .phases_target, .phases_best,
    .walk_best, .score, .q_stamp, .q_prev, .q_next, .pos] at hm_fl
  unfold varsLoop2MfSub
  sym =>
    fsteps
    ftactic =>
      rename_i _ v0L hv0L hlen_v0 _ _ v1L hv1L hlen_v1 _
        _ lvL hlvL hlen_lv _ _ rsL hrsL hlen_rs _
        _ phL hphL hlen_ph _ _ ptL hptL hlen_pt _
        _ pbL hpbL hlen_pb _ _ wbL hwbL hlen_wb _
        _ scL hscL hlen_sc _ _ qsL hqsL hlen_qs _
        _ qpL _ hlen_qp _ _ qnL _ hlen_qn _
        m_ps psL _ hlen_ps hm_ps
      unfocus_vars at hm_ps
      have hov_is_ov0 : vs.work_stk2[st2.nv.toNat]'hnv_wk = ov0 := by
        have htmp := hov0_wk
        rwa [← hnv_eq_mf, List.getElem?_eq_getElem hnv_wk, Option.some.injEq] at htmp
      have hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat
          (st2.mid.flagsL[ov0.toNat]?.getD 0#32) := by
        have hov0_fl : ov0.toNat < st2.mid.flagsL.length := hov_is_ov0 ▸ hov_fl
        rw [hfl1, List.getElem?_eq_getElem hov0_fl, Option.getD_some]
        apply congrArg (st2.mid.flagsL.set st2.nv.toNat)
        congr 1; exact congrArg BitVec.toNat hov_is_ov0
      let stB := vars_loop2_mf_body (qpL := qpL) (qnL := qnL) (psL := psL) st2
        (by rw [hnv_eq_mf]; exact hov0_wk) hov0_lv hov0_v hov0_ne hv0L
        (by rw [hv1L, vars_shl1_or1_nat (by omega), vars_neg_sext_trunc])
        hfl1_eq hlvL hrsL hphL hptL hpbL hwbL hscL hqsL
        hlen_v0 hlen_v1 hlen_fl1 hlen_lv hlen_rs hlen_ph hlen_pt
        hlen_pb hlen_wb hlen_sc hlen_qs hlen_qp hlen_qn hlen_ps
        (by rw [st2.mid.hvals, hL.values]; omega)
        (by rw [hlen_v0, st2.mid.hvals, hL.values]; omega)
        (by rw [st2.mid.hlevel]; have := hL.level; omega)
        (by rw [st2.mid.hreason]; have := hL.reason; omega)
      rw [varsWs_congr (v2 := midVals vs stB.mid)] at hm_ps
      exact hJ_b stB m_ps (sep_comm_mem hm_ps)

private theorem vars_loop2_wp (Γ : Env) (Q : Post []) (X : XPost)
    (old_cv ncv : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (stMF : VarsMfSt vs ncv.toNat old_cv.toNat)
    (R_hdr : Mem 64 → Prop) (m : Mem 64)
    (k_exit : Tup Val [i64, i64, i64, i64] → Expr Val Cont [])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hm_box : (R_hdr ⋆ Ws.At (varsLens h) vs) m)
    (hExit : ∀ (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (m2 : Mem 64),
      st2.nv.toNat = ncv.toNat →
      (R_hdr ⋆ Ws.At (varsLens h) (midVals vs st2.mid)) m2 →
      wp Γ Q X (k_exit (st2.nv, st2.tgt_asg, st2.bst_asg, st2.n_unass, ())) m2) :
    wp Γ Q X
      (varsLoop2SliceSub old_cv ncv h.values h.flags h.level h.reason h.phases h.phases_target
        h.phases_best h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos h.work_stk1
        h.work_stk2 stMF.mf_nv stMF.mf_val k_exit) m := by
  unfold varsLoop2SliceSub
  sym =>
    floop_inv
      (inv := fun (nv, tgt_asg, bst_asg, n_unass, ()) m2 =>
        ∃ st2 : VarsLoop2St vs ncv.toNat old_cv.toNat,
          st2.nv = nv ∧ st2.tgt_asg = tgt_asg ∧ st2.bst_asg = bst_asg ∧
          st2.n_unass = n_unass ∧
          (R_hdr ⋆ Ws.At (varsLens h) (midVals vs st2.mid)) m2)
      (μ := fun (nv, _, _, _, ()) => ncv.toNat - nv.toNat)
    · fjump
      ftactic =>
        let mid0 : VarsMidSt vs :=
          ⟨vs.values, vs.flags, vs.level, vs.reason, vs.phases, vs.phases_target,
           vs.phases_best, vs.walk_best, vs.score, vs.q_stamp, vs.q_prev, vs.q_next, vs.pos,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hmid0 : midVals vs mid0 = vs := by cases vs; rfl
        exact ⟨⟨0#64, 0#64, 0#64, 0#64, mid0, Nat.zero_le _,
          fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
          rfl, rfl, rfl, rfl, by rw [hmid0]; exact hm_box⟩
    · ftactic =>
        rename_i J2 m2 hstep2 st2 h1 h2 h3 h4 hm2
        subst h1 h2 h3 h4
      fsteps_nogrp
      · ftactic =>
          have hnv_lt : st2.nv.toNat < ncv.toNat := hc
          obtain ⟨hnv_wk, _, hnv_fl, hov_fl, _⟩ :=
            vars_loop2_bds st2.mid hmax_bd' hold_le hncv_le hL hstk_lt hnv_lt
          focus_vars [.work_stk2, .flags] at hm2
        fsteps_nogrp
        ftactic =>
          rename_i m_fl fl1 hfl1 hlen_fl1 hm_fl
          unfocus_vars at hm_fl
          rw [varsWs_congr (v2 := (midVals vs st2.mid).set .flags fl1)] at hm_fl
        fjoin (fun (tgt', bst', n_un', ()) mB =>
          ∃ stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat,
            stB.tgt_asg = tgt' ∧ stB.bst_asg = bst' ∧ stB.n_unass = n_un' ∧
            (R_hdr ⋆ Ws.At (varsLens h) (midVals vs stB.mid)) mB)
        · ftactic =>
            rename_i _ mB stB ht1 ht2 ht3 hmB
            subst ht1 ht2 ht3
            have hnv1 : (st2.nv + 1#64).toNat = st2.nv.toNat + 1 :=
              Common.bv64_add1_toNat (by omega)
          fsteps_nogrp
          · ftactic => erw [hnv1]; omega
          · ftactic =>
              exact ⟨⟨stB.tgt_asg, stB.bst_asg, stB.n_unass, st2.nv + 1#64, stB.mid,
                by rw [hnv1]; omega, by rw [hnv1]; exact stB.hvl,
                by rw [hnv1]; exact stB.hrsn, by rw [hnv1]; exact stB.htail_vals,
                by rw [hnv1]; exact stB.htail_lvl, by rw [hnv1]; exact stB.htail_rsn,
                by rw [hnv1]; exact stB.htail_fl, by rw [hnv1]; exact stB.htail_ph,
                by rw [hnv1]; exact stB.htail_pt, by rw [hnv1]; exact stB.htail_pb,
                by rw [hnv1]; exact stB.htail_wb, by rw [hnv1]; exact stB.htail_sc,
                by rw [hnv1]; exact stB.htail_qs⟩,
                rfl, rfl, rfl, rfl, hmB⟩
        · ftactic => rename_i J_b hJ_b
          fstep; fstep
          · ftactic =>
              exact vars_loop2_mf_wp Γ Q X h vs stMF st2 fl1 R_hdr m_fl J_b
                hmax_bd' hold_le hncv_le hL hstk_lt hnv_lt hc hnv_wk hov_fl hfl1 hlen_fl1 hm_fl
                fun stB m' hm' => hJ_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m'
                  ⟨stB, rfl, rfl, rfl, hm'⟩
          · ftactic =>
              let ov := vs.work_stk2[st2.nv.toNat]'hnv_wk
              have hnv_le_ov : st2.nv.toNat ≤ ov.toNat := by
                have htmp := (hstk_lt st2.nv.toNat hnv_lt).1
                rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
              have hov_lt_ov : ov.toNat < old_cv.toNat := by
                have htmp := (hstk_lt st2.nv.toNat hnv_lt).2
                rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
              have hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat
                  (st2.mid.flagsL[ov.toNat]?.getD 0#32) := by
                have hov_fl' : ov.toNat < st2.mid.flagsL.length := by
                  rw [st2.mid.hflags]; have := hL.flags; omega
                rw [hfl1, List.getElem?_eq_getElem hov_fl', Option.getD_some]
              exact vars_loop2_reg_wp Γ Q X h vs st2 fl1 ov R_hdr m_fl J_b
                hmax_bd' hold_le hL hnv_lt hncv_le
                (List.getElem?_eq_getElem hnv_wk) hnv_le_ov hov_lt_ov hfl1_eq hlen_fl1
                (sep_comm_mem hm_fl)
                (fun stB m' hm' => hJ_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m'
                  ⟨stB, rfl, rfl, rfl, hm'⟩)
      · ftactic =>
          exact hExit st2 m2 (by have := st2.hnv; omega) hm2

private theorem vars_after_qsi_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv ncv qsi' : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hlens : ArrLensOk h compactVarsArrs vs) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hpos_pre : 0 < h.cur_level.toNat →
      (∀ i < h.trail_end.toNat,
        let v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm_ws : (Eq (h.toBytes.At hp) ⋆ Ws.At (varsLens h) vs ⋆ swpSchedRegion h ⋆ R) m)
    (hQ : ∀ (tgt_asg bst_asg n_unass : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
      ArrLensOk h' compactVarsArrs vs' →
      vs'.frame_trail = vs.frame_trail.set 0 0#32 →
      (h.cur_level = 0#64 → vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32) →
      FrameDecOk h' vs'.frame_dec →
      VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level vs'.values vs'.level →
      VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
        vs.reason vs'.reason →
      (0 < h.cur_level.toNat →
        (∀ i < h.trail_end.toNat,
          let tl := (vs.trail[i]?.getD 0#32).toNat
          let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
          ((∀ j, i < j → j < h.trail_end.toNat →
            (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
            (vs'.trail_pos[mv]?.getD 0#32).toNat = i)) ∧
        ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
          let dl := (vs.frame_dec[L]?.getD 0#32).toNat
          let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.frame_dec[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2))) →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (varsAfterQsiSub hp old_cv ncv h.values h.flags h.level h.reason h.frame_trail
      h.frame_dec h.phases h.phases_target h.phases_best h.walk_best h.score h.q_stamp
      h.q_prev h.q_next h.pos h.work_stk1 h.work_stk2 qsi') m := by
  have hm_box : (VarsHdrBox hp h R ⋆ Ws.At (varsLens h) vs) m := vars_box_in hm_ws
  clear hm_ws
  fbox_ctx hctx := [hQ, hpos_pre, hlens]
  unfold varsAfterQsiSub
  sym =>
    fsteps_nogrp
    fjoin (fun (mf_nv, mf_val, nv_exit, ()) m1 => m1 = m ∧
      ∃ stMF : VarsMfSt vs ncv.toNat old_cv.toNat,
        stMF.mf_nv = mf_nv ∧ stMF.mf_val = mf_val ∧ stMF.nv_exit = nv_exit)
    · ftactic =>
        rename_i _ m1 hm1_eq stMF hmf1 hmf2 _
        rcases hm1_eq with rfl
        subst hmf1 hmf2
        funbox_ctx hctx => [hQ, hpos_pre, hlens]
        refine vars_loop2_wp Γ Q X old_cv ncv h vs stMF (VarsHdrBox hp h R) _
          (fun p => varsAfterLoop2Sub hp old_cv ncv h.values h.flags h.level h.reason
            h.frame_trail h.frame_dec h.phases h.phases_target h.phases_best h.walk_best
            h.score h.q_stamp h.q_prev h.q_next h.pos h.work_stk1 qsi'
            p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst)
          hmax_bd' hold_le hncv_le hL hstk_lt hm_box fun st2 m2 hncv_eq hm2 => ?_
        have hvl2 := hncv_eq ▸ st2.hvl
        have hrsn2 := hncv_eq ▸ st2.hrsn
        refine vars_loop3_wp Γ Q X h vs st2.mid ncv old_cv (VarsHdrBox hp h R) m2 _
          hmax_bd' hold_le hncv_le hL hvl2 hrsn2 hm2 fun st3 m3 _ hm3 => ?_
        exact vars_after_loop3_wp Γ Q X hp qsi' old_cv ncv st2.tgt_asg st2.bst_asg
          st2.n_unass h vs st3 R m3 hmax_bd32 hmax_bd' hold_le hncv_le htrl_le hlvl_le
          hlens hL hpos_pre (vars_box_out hm3) (hQ st2.tgt_asg st2.bst_asg st2.n_unass)
    · ftactic =>
        rename_i J_mf hJ_mf
        exact vars_mf_loop_wp Γ Q X h vs old_cv ncv (VarsHdrBox hp h R) m J_mf hmax_bd'
          hold_le hncv_le hL hstk_lt hm_box
          (fun stMF => hJ_mf (stMF.mf_nv, stMF.mf_val, stMF.nv_exit, ()) m
            ⟨rfl, stMF, rfl, rfl, rfl⟩)

/-! ## 3. Top-Level WP Theorem (`kissat_compact_variables_wp`) -/

private theorem vars_entry_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp : BitVec 64) (h : FullHdr) (R_ws : Mem 64 → Prop) (m : Mem 64)
    (k_body : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Expr Val Cont [])
    (hm : (Eq (h.toBytes.At hp) ⋆ R_ws) m)
    (hk : wp Γ Q X (k_body h.values h.flags h.level h.reason h.frame_trail h.frame_dec
      h.phases h.phases_target h.phases_best h.walk_best h.score h.q_stamp h.q_prev
      h.q_next h.pos h.work_stk1 h.work_stk2) m) :
    wp Γ Q X (varsEntrySliceSub hp k_body) m := by
  unfold varsEntrySliceSub
  sym =>
    fsteps_nogrp
    fsteps_nogrp
    ftactic => exact hk

public theorem kissat_compact_variables_wp (Γ : Env) :
    ∀ a m Q X, compactVarsSpec a m Q X → Func.wp Γ kissat_compact_variables_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmax_bd, _hcur_eq, hold_le, hncv_le, htrl_le, hlvl_le, hlens, hstk_lt, hpos_pre,
      hm, hQ⟩
  have hmax_bd32 : h.max_vars.toNat < 2 ^ 31 := by
    have := hmax_bd; unfold Ref.dimacsBound at this; omega
  have hmax_bd' : h.max_vars.toNat < 2 ^ 60 := by omega
  have hL := vars_arrLens_of_ok hlens
  rw [varsArrSet_eq_ws] at hm
  have hm_ws' : (Eq (h.toBytes.At hp) ⋆ Ws.At (varsLens h) vs ⋆ swpSchedRegion h ⋆ R) m := hm
  unfold Func.wp
  rw [varsEntrySliceSub_eq]
  refine vars_entry_wp Γ Q X hp h _ m _ (vars_sep_tail_in hm_ws') ?_
  sym =>
    fjoin_same
    · ftactic =>
        rename_i _ qsi'
        exact vars_after_qsi_wp Γ Q X hp old_cv ncv qsi' h vs R m hmax_bd32 hmax_bd'
          hold_le hncv_le htrl_le hlvl_le hlens hL hstk_lt hpos_pre hm_ws'
          (fun tgt bst nun => hQ tgt bst nun qsi')
    · ftactic =>
        rename_i Jq hJq
        exact vars_qsi_wp Γ Q X hp old_cv h vs R m Jq hmax_bd' hold_le hL hm_ws'
          (fun qsi_new => hJq (qsi_new, ()))

end LeanQbe.T.Examples.Kissat.Proofs.Compact
