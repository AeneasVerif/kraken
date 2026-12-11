/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_eval_equiv`
(`Proofs.Congruence.kissat_congruence_eval_equiv`)

Certifies `Src.Congruence.kissat_congruence_eval_equiv` against canonical
`Spec.Congruence.congEvalEquivSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem ee_carve_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEvalEquivArrs vs =
      (array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congEvalEquivArrs.filter (· ∉ [.repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congEvalEquivArrs) (vs := vs) [.repr]
    (by decide) congEvalEquivArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem ee_merge_repr (h : FullHdr) (vs : ArrVals) (repr' : List (BitVec 32)) :
    (array (t := i32) h.repr repr' ⋆
        ArrSet h (congEvalEquivArrs.filter (· ∉ [.repr])) vs) =
      ArrSet h congEvalEquivArrs (vs.set .repr repr') := by
  let vs' := vs.set .repr repr'
  have hrem : ArrSet h (congEvalEquivArrs.filter (· ∉ [.repr])) vs =
      ArrSet h (congEvalEquivArrs.filter (· ∉ [.repr])) vs' :=
    ArrSet.congr_vals fun c hc => by
      have hf := (List.mem_filter.mp hc).2
      simp only [decide_eq_true_eq] at hf
      have hnr : c ≠ .repr := fun he => hf (by simp [he])
      exact (ArrVals.get_set_ne vs hnr repr').symm
  have hm := ArrSet.merge (h := h) (as := congEvalEquivArrs) (vs := vs') [.repr]
    (by decide) congEvalEquivArrs_nodup (by decide)
  change (array (t := i32) h.repr vs'.repr ⋆
    ArrSet h (congEvalEquivArrs.filter (· ∉ [.repr])) vs) = _
  rw [hrem]
  simpa only [vs', ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem ee_carve_values (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEvalEquivArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h (congEvalEquivArrs.filter (· ∉ [.values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congEvalEquivArrs) (vs := vs) [.values]
    (by decide) congEvalEquivArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem ee_carve_equivFold (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEvalEquivArrs vs =
      (ArrSet h congEquivFoldArrs vs ⋆
        ArrSet h (congEvalEquivArrs.filter (· ∉ congEquivFoldArrs)) vs) :=
  ArrSet.carve congEquivFoldArrs congEquivFoldArrs_sub_evalEquiv
    congEvalEquivArrs_nodup (by decide)

private theorem ee_carve_enqVar (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEvalEquivArrs vs =
      (ArrSet h congEnqVarArrs vs ⋆
        ArrSet h (congEvalEquivArrs.filter (· ∉ congEnqVarArrs)) vs) :=
  ArrSet.carve congEnqVarArrs congEnqVarArrs_sub_evalEquiv
    congEvalEquivArrs_nodup (by decide)

private theorem ee_state_set_repr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {repr' : List (BitVec 32)}
    (hst : CongCoreState F0 F_cur congEvalEquivArrs h h vs vs)
    (hrl : repr'.length = 2 * h.max_vars.toNat)
    (hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    CongCoreState F0 F_cur congEvalEquivArrs h h vs (vs.set .repr repr') := by
  let vs' := vs.set .repr repr'
  have hun : ∀ c, c ≠ .repr → vs' c = vs c := fun c hc => ArrVals.get_set_ne vs hc repr'
  have hlen' : ArrLensOk h congEvalEquivArrs vs' := fun c hc => by
    by_cases hr : c = .repr
    · subst hr; exact hrl
    · rw [hun c hr]; exact hst.arr_lens c hc
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]
  have hgu' : vs'.glue_used[23]? = vs.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]
  exact ⟨hlen', hcore', UnitHdrFrame.refl h, hrefs', hrepr', hgu'⟩

private theorem ee_state_of_equivFold {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs vs_ef : ArrVals}
    (hst : CongCoreState F0 F_cur congEvalEquivArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_ef : ArrLensOk h' congEquivFoldArrs vs_ef)
    (hcore' : CongDenseCore F0 F_cur h' vs_ef)
    (hrefs_ef : arenaClauseRefs vs_ef.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_ef.repr)
    (hgu_ef : vs_ef.glue_used[23]? = vs.glue_used[23]?) :
    CongCoreState F0 F_cur congEvalEquivArrs h0 h' vs0
      (cgOverlay congEquivFoldArrs vs_ef vs) := by
  let vs_m := cgOverlay congEquivFoldArrs vs_ef vs
  have heq_ef : ∀ c ∈ congEquivFoldArrs, vs_m c = vs_ef c := fun c hc => cgOverlay_mem hc
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq_ef .values (by decide)) (heq_ef .level (by decide)) (heq_ef .reason (by decide))
    (heq_ef .trail (by decide)) (heq_ef .trail_pos (by decide)) (heq_ef .frame_trail (by decide))
    (heq_ef .arena (by decide)) (heq_ef .watch_vec (by decide)) (heq_ef .watch_stk (by decide))
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_ef hst.arr_lens
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs_m.arena = vs_ef.arena from heq_ef .arena (by decide), hrefs_ef]
    exact hst.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [show vs_m.repr = vs_ef.repr from heq_ef .repr (by decide)]
    exact hrepr'
  have hgu_m : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs_m.glue_used = vs_ef.glue_used from heq_ef .glue_used (by decide), hgu_ef]
    exact hst.glue_used23_eq
  exact ⟨hlen_m, hcore_m, hst.hdr.trans hhdr, hrefs_m, hrepr_m, hgu_m⟩

private theorem ee_state_set_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)}
    (hst : CongCoreState F0 F_cur congEvalEquivArrs h0 h vs0 vs)
    (hscl : scr'.length = h.scratch_cap.toNat) :
    CongCoreState F0 F_cur congEvalEquivArrs h0 h vs0 (vs.set .scratch_buf scr') := by
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ c, c ≠ .scratch_buf → vs' c = vs c := fun c hc =>
    ArrVals.get_set_ne vs hc scr'
  have hlen' : ArrLensOk h congEvalEquivArrs vs' := fun c hc => by
    by_cases hs : c = .scratch_buf
    · subst hs; exact hscl
    · rw [hun c hs]; exact hst.arr_lens c hc
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩

private theorem ee_congQueueCtx_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off ht_off ht_sz : Nat}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hctx : CongQueueCtx h scr g_len ctrl_off ht_off ht_sz) :
    CongQueueCtx h' scr g_len ctrl_off ht_off ht_sz := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  rcases hctx with h0 | hcap | ⟨ob, bo, to, io, qo, hlay⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by rw [hsc]; exact hcap))
  · refine Or.inr (Or.inr ⟨ob, bo, to, io, qo, ?_⟩)
    rcases hlay with ⟨c0, c1, c2, c3, c4, s0, s1, s2, s3, s6, s7, s9, c5, c6, c7, c8, c9, c10,
      c11, c12, c13, c14, c15, c16, c17⟩
    refine ⟨c0, by rw [hsc]; exact c1, by rw [hsc]; exact c2, c3, c4, s0, s1, s2, s3, s6, s7,
      s9, c5, c6, c7, c8, c9, c10, ?_, c12, c13, by rw [hsc]; exact c14, c15, c16, ?_⟩
    · rw [hcv]; exact c11
    · intro k hk; rw [hcv]; exact c17 k hk

private theorem ee_ctrlLayout_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off ob bo to io qo ht_off ht_sz : Nat}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hlay : CongCtrlLayout h scr g_len ctrl_off ob bo to io qo ht_off ht_sz) :
    CongCtrlLayout h' scr g_len ctrl_off ob bo to io qo ht_off ht_sz := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  rcases hlay with ⟨c0, c1, c2, c3, c4, s0, s1, s2, s3, s6, s7, s9, c5, c6, c7, c8, c9, c10,
    c11, c12, c13, c14, c15, c16, c17⟩
  refine ⟨c0, by rw [hsc]; exact c1, by rw [hsc]; exact c2, c3, c4, s0, s1, s2, s3, s6, s7,
    s9, c5, c6, c7, c8, c9, c10, ?_, c12, c13, by rw [hsc]; exact c14, c15, c16, ?_⟩
  · rw [hcv]; exact c11
  · intro k hk; rw [hcv]; exact c17 k hk

private theorem ee_ret_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp ctrl_off : BitVec 64}
    {g_len ht_off ht_sz : Nat} {ef : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hst : CongCoreState F0 F_cur congEvalEquivArrs h0 h vs0 vs)
    (hctx : CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz)
    (heq_scr : (ctrl_off.toNat = 0 ∨ h0.scratch_cap.toNat ≤ ctrl_off.toNat) →
      vs.scratch_buf = vs0.scratch_buf)
    (hpres : ∀ occ_bkt bkt_off tail_off inq_off q_off,
      CongCtrlLayout h0 vs0.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz →
      vs.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
      vs.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
      vs.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
      vs.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
      vs.scratch_buf[ctrl_off.toNat + 4]? = vs0.scratch_buf[ctrl_off.toNat + 4]? ∧
      vs.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
      vs.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
      vs.scratch_buf[ctrl_off.toNat + 8]? = vs0.scratch_buf[ctrl_off.toNat + 8]? ∧
      vs.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
      vs.scratch_buf[ctrl_off.toNat + 10]? = vs0.scratch_buf[ctrl_off.toNat + 10]? ∧
      vs.scratch_buf[ctrl_off.toNat + 11]? = vs0.scratch_buf[ctrl_off.toNat + 11]? ∧
      (∀ idx, idx ≠ ctrl_off.toNat + 5 →
        ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
        ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
        vs.scratch_buf[idx]? = vs0.scratch_buf[idx]?))
    (hef : ef = 0#64 ∨ ef = 1#64 ∨ ef = 2#64)
    (hef2 : ef = 2#64 → h.inconsistent ≠ 0#64 ∧ F0.Unsat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congEvalEquivArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalEquivArrs vs' →
      CongDenseCore F0 F_cur h' vs' →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongQueueCtx h' vs'.scratch_buf g_len ctrl_off.toNat ht_off ht_sz →
      ((ctrl_off.toNat = 0 ∨ h0.scratch_cap.toNat ≤ ctrl_off.toNat) →
        vs'.scratch_buf = vs0.scratch_buf) →
      (∀ occ_bkt bkt_off tail_off inq_off q_off,
        CongCtrlLayout h0 vs0.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off ht_sz →
        vs'.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
        vs'.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 4]? = vs0.scratch_buf[ctrl_off.toNat + 4]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
        vs'.scratch_buf[ctrl_off.toNat + 8]? = vs0.scratch_buf[ctrl_off.toNat + 8]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 10]? = vs0.scratch_buf[ctrl_off.toNat + 10]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 11]? = vs0.scratch_buf[ctrl_off.toNat + 11]? ∧
        (∀ idx, idx ≠ ctrl_off.toNat + 5 →
          ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
          ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
          vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?)) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' congEvalEquivArrs vs' ⋆ R) m' → Q (r, ()) m') :
    Q (ef, ()) m := by
  exact hQ ef h vs m hst.hdr.cfg hst.arr_lens hst.core hst.hdr.cur_vars hst.hdr.fuel
    hst.hdr.arena_len hst.hdr.tmp_len hst.hdr.min_clr_len hst.hdr.extend_len
    hst.hdr.delayed_len hst.hdr.d_eq
    hst.arena_refs hst.repr_inv hctx heq_scr hpres hef hef2 hst.glue_used23_eq hm

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_eval_equiv`. -/
public theorem kissat_congruence_eval_equiv_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec) :
    ∀ a m Q X, congEvalEquivSpec a m Q X →
      Func.wp Γ kissat_congruence_eval_equiv_body a m Q X := by
  rintro ⟨hp, a, b, next_ep, ctrl_off, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h0, vs0, g_len, ht_off, ht_sz, R, hlen0, hcore0, hrepr0, ha_lt, hb_lt, heqv,
      hctx0, hm0, hQ⟩
  have hst0 : CongCoreState F0 F_cur congEvalEquivArrs h0 h0 vs0 vs0 :=
    cg_coreState_init hlen0 hcore0 hrepr0
  have hrepr_len0 : vs0.repr.length = 2 * h0.max_vars.toNat := hlen0 .repr (by decide)
  rw [ee_carve_repr] at hm0
  unfold Func.wp kissat_congruence_eval_equiv_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
      refine ⟨F_cur, 2 * h0.cur_vars.toNat, vs0.repr,
        Eq (h0.At hp) ⋆ ArrSet h0 (congEvalEquivArrs.filter (· ∉ [.repr])) vs0 ⋆ R,
        hrepr0, ha_lt, sep_cast hm0 (by ac_rfl), ?_⟩
      intro ra repr1 m1 hrl1 hrepr1 hra_le hra_lt _ hm1
      have hm1' : (Eq (h0.At hp) ⋆ array (t := i32) h0.repr repr1 ⋆
          ArrSet h0 (congEvalEquivArrs.filter (· ∉ [.repr])) vs0 ⋆ R) m1 :=
        sep_cast hm1 (by ac_rfl)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
          refine ⟨F_cur, 2 * h0.cur_vars.toNat, repr1,
            Eq (h0.At hp) ⋆ ArrSet h0 (congEvalEquivArrs.filter (· ∉ [.repr])) vs0 ⋆ R,
            hrepr1, hb_lt, sep_cast hm1' (by ac_rfl), ?_⟩
          intro rb repr2 m2 hrl2 hrepr2 hrb_le hrb_lt _ hm2
          have hrl2' : repr2.length = 2 * h0.max_vars.toNat := hrl2.trans (hrl1.trans hrepr_len0)
          let vs2 := vs0.set .repr repr2
          have hst2 := ee_state_set_repr hst0 hrl2' hrepr2
          have hm2_pack : (Eq (h0.At hp) ⋆ ArrSet h0 congEvalEquivArrs vs2 ⋆ R) m2 := by
            rw [← ee_merge_repr]; exact sep_cast hm2 (by ac_rfl)
          have hscr2 : vs2.scratch_buf = vs0.scratch_buf :=
            ArrVals.get_set_ne (b := .scratch_buf) (a := .repr) vs0 (by decide) repr2
          have hctx2 : CongQueueCtx h0 vs2.scratch_buf g_len ctrl_off.toNat ht_off ht_sz := by
            rw [hscr2]; exact hctx0
          refine wp_join_group (ts := [.bool]) (fun _ md => md = m2)
            (fun _ _ md hmd => ?_) (fun _ _ => ?_)
          · subst md
            refine wp_join_group (ts := [i32])
              (fun (lg, ()) ml => ml = m2 ∧ lg.toNat < 2 * h0.cur_vars.toNat)
              (fun _ ⟨lg, ⟨⟩⟩ ml ⟨hml, hlg_lt⟩ => ?_) (fun _ _ => ?_)
            · subst ml
              have hm2_ef : (Eq (h0.At hp) ⋆ ArrSet h0 congEquivFoldArrs vs2 ⋆
                  (ArrSet h0 (congEvalEquivArrs.filter (· ∉ congEquivFoldArrs)) vs2 ⋆ R)) m2 := by
                rw [ee_carve_equivFold] at hm2_pack; exact sep_cast hm2_pack (by ac_rfl)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEquiv
                  refine ⟨F0, F_cur, h0, vs2,
                    ArrSet h0 (congEvalEquivArrs.filter (· ∉ congEquivFoldArrs)) vs2 ⋆ R,
                    (fun t ht => hst2.arr_lens t (congEquivFoldArrs_sub_evalEquiv ht)),
                    hst2.core, hst2.repr_inv, ha_lt, hb_lt, heqv, hm2_ef, ?_⟩
                  intro ef h3 vs_ef m3 hcfg3 hlen3 hcore3 hcv3 hfu3 hal3 htl3 hmc3 hex3 hdel3 hd3
                    har3 hrepr3 hef_r hef2 hgu3 hm3
                  have hhdr3 : UnitHdrFrame h0 h3 :=
                    ⟨hcfg3, hcv3, hfu3, hal3, htl3, hmc3, hex3, hdel3, hd3⟩
                  let vs3 := cgOverlay congEquivFoldArrs vs_ef vs2
                  have hst3 := ee_state_of_equivFold hst2 hhdr3 hlen3 hcore3 har3 hrepr3 hgu3
                  have hscr3 : vs3.scratch_buf = vs0.scratch_buf := by
                    have h1 : vs3.scratch_buf = vs2.scratch_buf :=
                      cgOverlay_not_mem (a := .scratch_buf) (by decide)
                    exact h1.trans hscr2
                  have hctx3 : CongQueueCtx h3 vs3.scratch_buf g_len ctrl_off.toNat ht_off ht_sz :=
                    ee_congQueueCtx_hdr hcfg3 hcv3 (by rw [hscr3]; exact hctx0)
                  have hm3_pack : (Eq (h3.At hp) ⋆ ArrSet h3 congEvalEquivArrs vs3 ⋆ R) m3 := by
                    have hrest :
                        ArrSet h0 (congEvalEquivArrs.filter (· ∉ congEquivFoldArrs)) vs2 =
                        ArrSet h3 (congEvalEquivArrs.filter (· ∉ congEquivFoldArrs)) vs2 :=
                      ArrSet.congr_hdr hcfg3
                    rw [cgOverlay_arrSet congEquivFoldArrs_sub_evalEquiv
                      congEvalEquivArrs_nodup (by decide), ← hrest]
                    exact sep_cast hm3 (by ac_rfl)
                  clear hm3
                  let EePost : Mem 64 → Prop := fun m' =>
                    ∃ vs' : ArrVals,
                      CongCoreState F0 F_cur congEvalEquivArrs h0 h3 vs0 vs' ∧
                      CongQueueCtx h3 vs'.scratch_buf g_len ctrl_off.toNat ht_off ht_sz ∧
                      ((ctrl_off.toNat = 0 ∨ h0.scratch_cap.toNat ≤ ctrl_off.toNat) →
                        vs'.scratch_buf = vs0.scratch_buf) ∧
                      (∀ occ_bkt bkt_off tail_off inq_off q_off,
                        CongCtrlLayout h0 vs0.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off
                          tail_off inq_off q_off ht_off ht_sz →
                        vs'.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 4]? =
                          vs0.scratch_buf[ctrl_off.toNat + 4]? ∧
                        vs'.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 8]? =
                          vs0.scratch_buf[ctrl_off.toNat + 8]? ∧
                        vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
                        vs'.scratch_buf[ctrl_off.toNat + 10]? =
                          vs0.scratch_buf[ctrl_off.toNat + 10]? ∧
                        vs'.scratch_buf[ctrl_off.toNat + 11]? =
                          vs0.scratch_buf[ctrl_off.toNat + 11]? ∧
                        (∀ idx, idx ≠ ctrl_off.toNat + 5 →
                          ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
                          ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
                          vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?)) ∧
                      (Eq (h3.At hp) ⋆ ArrSet h3 congEvalEquivArrs vs' ⋆ R) m'
                  have hee_same : EePost m3 := by
                    refine ⟨vs3, hst3, hctx3, fun _ => hscr3, ?_, hm3_pack⟩
                    intro o bo to io qo hlay
                    rcases hlay with ⟨_, _, hc12, _, _, ho, hbo, hio, hqo, h6, h7, h9, _⟩
                    have hc_lt : ctrl_off.toNat + 12 ≤ vs0.scratch_buf.length := by
                      have hlen_s0 := hlen0 .scratch_buf (by decide)
                      change vs0.scratch_buf.length = h0.scratch_cap.toNat at hlen_s0
                      omega
                    have hsome : ∀ k val, k < 12 →
                        vs0.scratch_buf[ctrl_off.toNat + k]?.getD 0#32 = val →
                        vs0.scratch_buf[ctrl_off.toNat + k]? = some val := fun k val hk he => by
                      rw [List.getElem?_eq_getElem (by omega)] at he ⊢
                      simp only [Option.getD_some] at he; rw [he]
                    rw [hscr3]
                    exact ⟨hsome 0 _ (by omega) ho, hsome 1 _ (by omega) hbo,
                      hsome 2 _ (by omega) hio, hsome 3 _ (by omega) hqo, rfl,
                      hsome 6 _ (by omega) h6, hsome 7 _ (by omega) h7, rfl,
                      hsome 9 _ (by omega) h9, rfl, rfl, fun _ _ _ _ => rfl⟩
                  dsimp only
                  refine wp_join0 EePost ?_ ?_
                  · rintro J_r m_r ⟨vs', hst', hctx', heq', hpres', hm_r⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ee_ret_done hst' hctx' heq' hpres' hef_r hef2 hm_r hQ
                  · intro J_r hJr
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hm3_enq : (Eq (h3.At hp) ⋆ ArrSet h3 congEnqVarArrs vs3 ⋆
                                    (ArrSet h3 (congEvalEquivArrs.filter (· ∉ congEnqVarArrs))
                                      vs3 ⋆ R)) m3 := by
                                  rw [ee_carve_enqVar] at hm3_pack
                                  exact sep_cast hm3_pack (by ac_rfl)
                                refine wp_call_of_spec _ _ ?_
                                dsimp only [vals, Arg.val]; apply hEnq
                                refine ⟨h3, vs3, g_len, ht_off, ht_sz,
                                  ArrSet h3 (congEvalEquivArrs.filter (· ∉ congEnqVarArrs)) vs3 ⋆
                                    R,
                                  hst3.core.bounds.cur_vars_le, hst3.core.caps.scratch_cap_lt,
                                  (fun c hc => hst3.arr_lens c (congEnqVarArrs_sub_evalEquiv hc)),
                                  hctx3, hm3_enq, ?_⟩
                                intro scr' m4 hscl4 hctx4 hzero4 hlay_pres4 hm4
                                have hsc3 : h3.scratch_cap = h0.scratch_cap :=
                                  congrArg FullHdrCfg.scratch_cap hcfg3
                                let vs4 := vs3.set .scratch_buf scr'
                                have hst4 := ee_state_set_scr hst3 hscl4
                                have hm4_pack :
                                    (Eq (h3.At hp) ⋆ ArrSet h3 congEvalEquivArrs vs4 ⋆ R) m4 := by
                                  have hrest :
                                      ArrSet h3 (congEvalEquivArrs.filter (· ∉ congEnqVarArrs))
                                        vs3 =
                                      ArrSet h3 (congEvalEquivArrs.filter (· ∉ congEnqVarArrs))
                                        vs4 :=
                                    ArrSet.congr_vals fun c hc => by
                                      have hf := (List.mem_filter.mp hc).2
                                      simp only [decide_eq_true_eq] at hf
                                      have hns : c ≠ .scratch_buf := fun he =>
                                        hf (by subst he; decide)
                                      exact (ArrVals.get_set_ne vs3 hns scr').symm
                                  rw [ee_carve_enqVar, ← hrest]
                                  change (Eq (h3.At hp) ⋆ ArrSet h3 congEnqVarArrs vs4 ⋆
                                    (ArrSet h3 (congEvalEquivArrs.filter (· ∉ congEnqVarArrs))
                                      vs3 ⋆ R)) m4 at hm4
                                  exact sep_cast hm4 (by ac_rfl)
                                have hvs4_scr : vs4.scratch_buf = scr' :=
                                  ArrVals.get_set_self vs3 .scratch_buf scr'
                                have hzero4' : (ctrl_off.toNat = 0 ∨
                                    h0.scratch_cap.toNat ≤ ctrl_off.toNat) →
                                    vs4.scratch_buf = vs0.scratch_buf := fun hd => by
                                  rw [hvs4_scr, hzero4 (by rw [hsc3]; exact hd), hscr3]
                                have hpres4 : ∀ o bo to io qo,
                                    CongCtrlLayout h0 vs0.scratch_buf g_len ctrl_off.toNat o bo
                                      to io qo ht_off ht_sz →
                                    vs4.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 o) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 1]? =
                                      some (BitVec.ofNat 32 bo) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 2]? =
                                      some (BitVec.ofNat 32 io) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 3]? =
                                      some (BitVec.ofNat 32 qo) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 4]? =
                                      vs0.scratch_buf[ctrl_off.toNat + 4]? ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 6]? =
                                      some (BitVec.ofNat 32 ht_off) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 7]? =
                                      some (BitVec.ofNat 32 ht_sz) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 8]? =
                                      vs0.scratch_buf[ctrl_off.toNat + 8]? ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 9]? =
                                      some (BitVec.ofNat 32 to) ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 10]? =
                                      vs0.scratch_buf[ctrl_off.toNat + 10]? ∧
                                    vs4.scratch_buf[ctrl_off.toNat + 11]? =
                                      vs0.scratch_buf[ctrl_off.toNat + 11]? ∧
                                    (∀ idx, idx ≠ ctrl_off.toNat + 5 →
                                      ¬ (qo ≤ idx ∧ idx < qo + o) →
                                      ¬ (io ≤ idx ∧ idx < io + congInqWords h0.cur_vars.toNat) →
                                      vs4.scratch_buf[idx]? = vs0.scratch_buf[idx]?) := by
                                  intro o bo to io qo hlay0
                                  have hlay3 : CongCtrlLayout h3 vs3.scratch_buf g_len
                                      ctrl_off.toNat o bo to io qo ht_off ht_sz := by
                                    rw [hscr3]; exact ee_ctrlLayout_hdr hcfg3 hcv3 hlay0
                                  obtain ⟨p0, p1, p2, p3, p4, p6, p7, p8, p9, p10, p11, prest⟩ :=
                                    hlay_pres4 o bo to io qo hlay3
                                  rw [hvs4_scr]
                                  rw [hscr3] at p4 p8 p10 p11 prest
                                  refine ⟨p0, p1, p2, p3, p4, p6, p7, p8, p9, p10, p11,
                                    fun idx h5 hq hi => ?_⟩
                                  rw [← hcv3] at hi; exact prest idx h5 hq hi
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨vs4, hst4, hctx4, hzero4', hpres4, hm4_pack⟩
            · sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, hra_lt⟩
                · ftactic => exact ⟨rfl, hrb_lt⟩
          · have hm2_val : (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs2.values ⋆
                (ArrSet h0 (congEvalEquivArrs.filter (· ∉ [.values])) vs2 ⋆ R)) m2 := by
              rw [ee_carve_values] at hm2_pack; exact sep_cast hm2_pack (by ac_rfl)
            clear hm2_pack
            have hvals_len : vs2.values.length = 2 * h0.max_vars.toNat :=
              hst2.arr_lens .values (by decide)
            have hra_vlen : ra.toNat < vs2.values.length := by
              have := hst2.core.bounds.cur_vars_le; omega
            have hrb_vlen : rb.toNat < vs2.values.length := by
              have := hst2.core.bounds.cur_vars_le; omega
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => rfl
              · ftactic => rfl
              · ftactic => rfl
              · ftactic => rfl
