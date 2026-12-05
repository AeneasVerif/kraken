/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_save_clear_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_restore_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Top-level V2 Binary-Rebuild Tail Helpers for `kissat_congruence`
(`Proofs.Congruence.CongTopBinRebuild`)

Modular FrameCalc V2 WP proofs for the post-`defrag_vectors` tail of `kissat_congruence`:
`do_bin_rebuild` scan, `save_clear_bins`, `forward_subsume`, `restore_bins`, `eq_cnt`/
`flush_binary_watches`, and `tarjan_mark`/`res_sz`/`ant_sz` cleanup.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Saved Binary Buffer State & Restore/Save Helpers -/

public inductive CgBinBufKind where
  | arenaTail
  | redRefs
  | workStk1

@[expose] public def CgBinBufInv (F_cur : List (List Nat)) (cv nb : Nat)
    (buf : List (BitVec 32)) : Prop :=
  nb ≤ buf.length ∧ nb % 2 = 0 ∧
    ∀ k, 2 * k + 1 < nb →
      (buf[2 * k]?.getD 0#32).toNat < 2 * cv ∧
      (buf[2 * k + 1]?.getD 0#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(buf[2 * k]?.getD 0#32).toNat, (buf[2 * k + 1]?.getD 0#32).toNat])

@[expose] public def CgBinBufState (F_cur : List (List Nat)) (do_br : Bool)
    (bp bcap nb : BitVec 64) (h : FullHdr) (vs : ArrVals) : Prop :=
  if do_br then
    nb.toNat ≤ bcap.toNat ∧ nb.toNat % 2 = 0 ∧
      ∃ kind : CgBinBufKind,
        match kind with
        | .arenaTail =>
            bp = h.arena + h.arena_len * 4#64 ∧
            h.arena_len.toNat + bcap.toNat ≤ h.arena_cap.toNat ∧
            CgBinBufInv F_cur h.cur_vars.toNat nb.toNat (vs.arena.drop h.arena_len.toNat)
        | .redRefs =>
            bp = h.red_refs ∧ bcap.toNat ≤ h.red_cap.toNat ∧
            CgBinBufInv F_cur h.cur_vars.toNat nb.toNat vs.red_refs
        | .workStk1 =>
            bp = h.work_stk1 ∧ bcap.toNat ≤ 2 * h.max_vars.toNat ∧
            CgBinBufInv F_cur h.cur_vars.toNat nb.toNat vs.work_stk1
  else True

private theorem cg_binBufInv_congr {F_cur : List (List Nat)} {cv nb : Nat}
    {xs ys : List (BitVec 32)} (hinv : CgBinBufInv F_cur cv nb xs)
    (hlen : ys.length = xs.length) (heq : ∀ i, i < nb → ys[i]? = xs[i]?) :
    CgBinBufInv F_cur cv nb ys := by
  have h1 := hinv.1
  refine ⟨by omega, hinv.2.1, fun k hk => ?_⟩
  rw [heq (2 * k) (by omega), heq (2 * k + 1) (by omega)]
  exact hinv.2.2 k hk

private theorem cg_binBufState_after_fwd {F_cur : List (List Nat)} {do_br : Bool}
    {bp bcap nb : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals}
    (hbs : CgBinBufState F_cur do_br bp bcap nb h vs)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (har_len : vs'.arena.length = vs.arena.length)
    (har_tail : ∀ idx, h.arena_len.toNat ≤ idx → vs'.arena[idx]? = vs.arena[idx]?)
    (hred : vs'.red_refs = vs.red_refs) (hws1 : vs'.work_stk1 = vs.work_stk1) :
    CgBinBufState F_cur do_br bp bcap nb h' vs' := by
  cases do_br
  · trivial
  · simp only [CgBinBufState, ↓reduceIte] at hbs ⊢
    obtain ⟨hle, hev, kind, hk⟩ := hbs
    refine ⟨hle, hev, kind, ?_⟩
    cases kind with
    | arenaTail =>
      obtain ⟨hbp, hcap, hinv⟩ := hk
      have ha_eq : h'.arena = h.arena := congrArg FullHdrCfg.arena hcfg
      have hac_eq : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
      refine ⟨by rw [ha_eq, hal]; exact hbp, by rw [hal, hac_eq]; exact hcap, ?_⟩
      rw [hcv, hal]
      refine cg_binBufInv_congr hinv (by simp [har_len]) (fun i _ => ?_)
      simp only [List.getElem?_drop]
      exact har_tail (h.arena_len.toNat + i) (Nat.le_add_right _ _)
    | redRefs =>
      obtain ⟨hbp, hcap, hinv⟩ := hk
      have hr_eq : h'.red_refs = h.red_refs := congrArg FullHdrCfg.red_refs hcfg
      have hrc_eq : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
      rw [hr_eq, hrc_eq, hcv, hred]; exact ⟨hbp, hcap, hinv⟩
    | workStk1 =>
      obtain ⟨hbp, hcap, hinv⟩ := hk
      have hw_eq : h'.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
      have hmx_eq : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
      rw [hw_eq, hmx_eq, hcv, hws1]; exact ⟨hbp, hcap, hinv⟩

private theorem cg_coreState_set_repr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {repr' : List (BitVec 32)} (hlen : repr'.length = vs.repr.length)
    (hinv : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    CongCoreState F0 F_cur congAllArrs h0 h vs0 (vs.set .repr repr') := by
  let vs' := vs.set .repr repr'
  have hlen_r : repr'.length = expectedArrLen h .repr :=
    hlen.trans (hst.arr_lens .repr (by decide))
  have hlen' : ArrLensOk h congAllArrs vs' := cg_arrLensOk_set hst.arr_lens hlen_r
  have hne : ∀ b, b ≠ .repr → vs'.get b = vs.get b := fun b hb => ArrVals.get_set_ne vs hb repr'
  have hcore' : CongDenseCore F0 F_cur h vs' :=
    cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero rfl rfl
      hst.core.witness.inconsistent_sound
      (hne .values (by decide)) (hne .level (by decide)) (hne .reason (by decide))
      (hne .trail (by decide)) (hne .trail_pos (by decide)) (hne .frame_trail (by decide))
      (hne .arena (by decide)) (hne .watch_vec (by decide)) (hne .watch_stk (by decide))
  have har' : vs'.arena = vs.arena := hne .arena (by decide)
  have hgu' : vs'.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hrp' : vs'.repr = repr' := ArrVals.get_set_self vs .repr repr'
  exact ⟨hlen', hcore', hst.hdr, by rw [har']; exact hst.arena_refs,
    by rw [hrp']; exact hinv, by rw [hgu']; exact hst.glue_used23_eq⟩

private theorem cg_array_split_arena {h : FullHdr} {ar : List (BitVec 32)}
    (hlen : h.arena_len.toNat ≤ ar.length) :
    array (t := i32) h.arena ar =
      (array (t := i32) h.arena (ar.take h.arena_len.toNat) ⋆
       array (t := i32) (h.arena + h.arena_len * 4#64) (ar.drop h.arena_len.toNat)) := by
  have htake : (ar.take h.arena_len.toNat).length = h.arena_len.toNat :=
    List.length_take_of_le hlen
  have haddr : BitVec.ofNat 64 (i32.bytes * (ar.take h.arena_len.toNat).length) =
      h.arena_len * 4#64 := by
    rw [htake, show i32.bytes = 4 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mul_comm]
  have happ := array_append (t := i32) h.arena (ar.take h.arena_len.toNat)
    (ar.drop h.arena_len.toNat)
  rw [List.take_append_drop, haddr] at happ
  exact happ

private theorem cg_restore_bins_call_wp (Γ : Env)
    (hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp bp bcap nb : BitVec 64} {J : Cont []}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hbs : CgBinBufState F_cur true bp bcap nb h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → J () m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "kissat_cong_restore_bins"
      (.var hp, (.var bp, (.var nb, ()))) fun _ => .jump J ()) m := by
  simp only [CgBinBufState, ↓reduceIte] at hbs
  obtain ⟨_hle_cap, hev, kind, hk⟩ := hbs
  have hsub_rb : ∀ a ∈ congRestoreBinsArrs ++ [.wsort], a ∈ congAllArrs := by decide
  have htr : ClauseTrailOk F0 F_cur h vs :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := hst.core.witness.trail_lits_lt
      trail_vars_nodup := hst.core.witness.trail_vars_nodup
      vals_domain := hst.core.witness.vals_domain
      vals_neg_iff := hst.core.witness.vals_neg_iff
      trail_vals_true := hst.core.witness.trail_vals_true
      vals_pos_on_trail := hst.core.witness.vals_pos_on_trail
      vals_lvl_le := hst.core.witness.vals_lvl_le
      dec_earliest := hst.core.witness.dec_earliest
      levels_inhabited := hst.core.witness.levels_inhabited
      vals_level0_sound := hst.core.witness.vals_level0_sound
      trail_pos_inv := hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := hst.core.witness.frame_trail_lt
      frame_trail_mono := hst.core.witness.frame_trail_mono
      frame_trail_before_lt := hst.core.witness.frame_trail_before_lt }
  have hrb_post : ∀ (b : ArrayFieldTag)
      (hb : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag))
      (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' (congRestoreBinsArrs ++ [.wsort]) vs' →
      h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
      h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
      h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
      ClauseTrailOk F0 F_cur h' vs' →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs.arena vs'.watch_vec vs'.watch_stk →
      (Eq (h'.At hp) ⋆ ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' ⋆ arrAtom h b vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [b])) vs ⋆ R) m' →
      J () m' := by
    intro b hb h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel hd hcl0 hdm htr' hmw' hm'
    let vs_m := cgOverlay (congRestoreBinsArrs ++ [.wsort]) vs' vs
    have hst' := cg_coreState_of_restoreBins hst
      ⟨hcfg, hcv, hfl, hal, htmp, hmc, hext, hdel, hd⟩ hdb' hlen' hcl0 hdm htr' hmw'
    have hlm' : CongLitMarksClear h'.max_vars.toNat vs_m.lit_mark := by
      change CongLitMarksClear h'.max_vars.toNat (vs_m.get .lit_mark)
      rw [cgOverlay_not_mem (a := .lit_mark) (by decide),
        show h'.max_vars = h.max_vars from congrArg FullHdrCfg.max_vars hcfg]
      exact hlm
    have hm_all : (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs_m ⋆ R) m' := by
      have hcarve := cg_carve_restoreBins_with h' vs_m b hb
      have h1 : ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs_m =
          ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' :=
        ArrSet.congr_vals fun _ ha => cgOverlay_mem ha
      have hb_not : b ∉ congRestoreBinsArrs ++ [.wsort] := by
        rcases List.mem_cons.mp hb with rfl | hb2
        · decide
        · rcases List.mem_cons.mp hb2 with rfl | hb3
          · decide
          · rcases List.mem_cons.mp hb3 with rfl | hb4
            · decide
            · cases hb4
      have h2 : arrAtom h' b vs_m = arrAtom h b vs := by
        rw [← arrAtom_congr_hdr hcfg b]
        rcases List.mem_cons.mp hb with rfl | hb2
        · dsimp only [arrAtom]
          rw [show vs_m.arena = vs.arena from cgOverlay_not_mem (a := .arena) (by decide)]
        · rcases List.mem_cons.mp hb2 with rfl | hb3
          · dsimp only [arrAtom]
            rw [show vs_m.red_refs = vs.red_refs from
              cgOverlay_not_mem (a := .red_refs) (by decide)]
          · rcases List.mem_cons.mp hb3 with rfl | hb4
            · dsimp only [arrAtom]
              rw [show vs_m.work_stk1 = vs.work_stk1 from
                cgOverlay_not_mem (a := .work_stk1) (by decide)]
            · cases hb4
      have h3 : ArrSet h' (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [b])) vs_m =
          ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [b])) vs := by
        rw [← ArrSet.congr_hdr hcfg]
        exact ArrSet.congr_vals fun a ha => by
          have hf := (List.mem_filter.mp ha).2
          simp only [decide_eq_true_eq, List.mem_append, not_or] at hf
          exact cgOverlay_not_mem (by simp [hf.1])
      rw [hcarve, h1, h2, h3]; framecalc
    exact hJ h' vs_m m' hst' hlm' hm_all
  cases kind with
  | arenaTail =>
    obtain ⟨hbp, _hcap, hinv⟩ := hk
    subst hbp
    have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
    have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
      rw [har_len]; exact hst.core.bounds.arena_len_le
    have hbuf_lt : (vs.arena.drop h.arena_len.toNat).length < 2 ^ 61 := by
      have h2 := hst.core.bounds.arena_cap_lt; unfold dimacsBound at h2; simp [har_len]; omega
    have hm_c : (Eq (h.At hp) ⋆ ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆
        array (t := i32) (h.arena + h.arena_len * 4#64) (vs.arena.drop h.arena_len.toNat) ⋆
        (array (t := i32) h.arena (vs.arena.take h.arena_len.toNat) ⋆
         ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.arena])) vs ⋆
         R)) m := by
      rw [cg_carve_restoreBins_with h vs .arena (by decide)] at hm
      dsimp only [arrAtom] at hm
      rw [cg_array_split_arena hal_le] at hm
      framecalc
    c0_hcall hRestore
    refine ⟨F0, F_cur, h, vs, vs.arena, vs.arena.drop h.arena_len.toNat,
      array (t := i32) h.arena (vs.arena.take h.arena_len.toNat) ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.arena])) vs ⋆ R,
      hst.core.bounds, (fun _ ha => hst.arr_lens _ (hsub_rb _ ha)), htr, hst.core.witness.watches,
      hst.core.cur_level_zero, hinv.1, hbuf_lt, hev, hinv.2.2, hm_c,
      fun h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel hd hcl0 hdm htr' hmw' _
        hm' => ?_⟩
    have hm_back : (Eq (h'.At hp) ⋆ ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' ⋆
        arrAtom h .arena vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.arena])) vs ⋆
        R) m' := by
      dsimp only [arrAtom]
      rw [cg_array_split_arena hal_le]; framecalc
    exact hrb_post .arena (by decide) h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel
      hd hcl0 hdm htr' hmw' hm_back
  | redRefs =>
    obtain ⟨hbp, _hcap, hinv⟩ := hk
    subst hbp
    have hbuf_lt : vs.red_refs.length < 2 ^ 61 := by
      have hlen_rr : vs.red_refs.length = h.red_cap.toNat := hst.arr_lens .red_refs (by decide)
      have hrc := hst.core.caps.red_cap_lt; unfold dimacsBound at hrc; omega
    have hm_c : (Eq (h.At hp) ⋆ ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆
        array (t := i32) h.red_refs vs.red_refs ⋆
        (ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.red_refs])) vs ⋆
         R)) m := by
      rw [cg_carve_restoreBins_with h vs .red_refs (by decide)] at hm
      dsimp only [arrAtom] at hm
      framecalc
    c0_hcall hRestore
    refine ⟨F0, F_cur, h, vs, vs.arena, vs.red_refs,
      ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.red_refs])) vs ⋆ R,
      hst.core.bounds, (fun _ ha => hst.arr_lens _ (hsub_rb _ ha)), htr, hst.core.witness.watches,
      hst.core.cur_level_zero, hinv.1, hbuf_lt, hev, hinv.2.2, hm_c,
      fun h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel hd hcl0 hdm htr' hmw' _
        hm' => ?_⟩
    have hm_back : (Eq (h'.At hp) ⋆ ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' ⋆
        arrAtom h .red_refs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.red_refs])) vs ⋆
        R) m' := by
      dsimp only [arrAtom]; framecalc
    exact hrb_post .red_refs (by decide) h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel
      hd hcl0 hdm htr' hmw' hm_back
  | workStk1 =>
    obtain ⟨hbp, _hcap, hinv⟩ := hk
    subst hbp
    have hbuf_lt : vs.work_stk1.length < 2 ^ 61 := by
      have hlen_w1 : vs.work_stk1.length = 2 * h.max_vars.toNat :=
        hst.arr_lens .work_stk1 (by decide)
      have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx; omega
    have hm_c : (Eq (h.At hp) ⋆ ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        (ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.work_stk1])) vs ⋆
         R)) m := by
      rw [cg_carve_restoreBins_with h vs .work_stk1 (by decide)] at hm
      dsimp only [arrAtom] at hm
      framecalc
    c0_hcall hRestore
    refine ⟨F0, F_cur, h, vs, vs.arena, vs.work_stk1,
      ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.work_stk1])) vs ⋆ R,
      hst.core.bounds, (fun _ ha => hst.arr_lens _ (hsub_rb _ ha)), htr, hst.core.witness.watches,
      hst.core.cur_level_zero, hinv.1, hbuf_lt, hev, hinv.2.2, hm_c,
      fun h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel hd hcl0 hdm htr' hmw' _
        hm' => ?_⟩
    have hm_back : (Eq (h'.At hp) ⋆ ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' ⋆
        arrAtom h .work_stk1 vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [.work_stk1])) vs ⋆
        R) m' := by
      dsimp only [arrAtom]; framecalc
    exact hrb_post .work_stk1 (by decide) h' vs' m' hcfg hdb' hlen' hcv hfl hal htmp hmc hext hdel
      hd hcl0 hdm htr' hmw' hm_back

/-! ## 2. Cleanup Loop (`tarjan_mark[0..cv) := 0`, `res_sz := 0`, `ant_sz := 0`) -/

@[expose] public def cg_clr_tmk_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv pTmk : V i64) (k_ret : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.1, (.var cv, ()))⟩ fun c =>
    .jnz (.var c.1)
      (.let_ ⟨.mul i64, (.var p.1, (.imm 4, ()))⟩ fun off =>
       .let_ ⟨.add i64, (.var pTmk, (.var off.1, ()))⟩ fun addr =>
       .store (t := i32) (.imm 0) (.var addr.1)
       (.let_ ⟨.add i64, (.var p.1, (.imm 1, ()))⟩ fun nxt =>
        .jump Js.1 (.var nxt.1, ())))
      (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun ar =>
       .store (t := i64) (.imm 0) (.var ar.1)
       (.let_ ⟨.add i64, (.var hp, (.imm 1136, ()))⟩ fun aa =>
        .store (t := i64) (.imm 0) (.var aa.1) k_ret))) .nil)
  fun Js => .jump Js.1 (.imm 0, ())

private theorem cg_clr_tmk_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {k_ret : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hk : ∀ h' vs' m', h' = (h.set_ant_sz 0#64).set_res_sz 0#64 →
      CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → wp Γ Q X k_ret m') :
    wp Γ Q X (cg_clr_tmk_expr hp h0.cur_vars h0.tarjan_mark k_ret) m := by
  have hcv_e : h0.cur_vars = h.cur_vars := hst.hdr.cur_vars.symm
  have htmk_e : h0.tarjan_mark = h.tarjan_mark := (congrArg FullHdrCfg.tarjan_mark hst.hdr.cfg).symm
  rw [hcv_e, htmk_e]
  unfold cg_clr_tmk_expr
  have hm_c : (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      (ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs ⋆ R)) m := by
    rw [cg_carve_tmk] at hm; framecalc
  have hlen_t0 : vs.tarjan_mark.length = 2 * h.max_vars.toNat :=
    hst.arr_lens .tarjan_mark (by decide)
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hst.core.bounds.cur_vars_le
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hst.core.bounds.max_vars_lt
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) mv => ∃ tmk : List (BitVec 32), tmk.length = 2 * h.max_vars.toNat ∧
      v.toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_mark tmk ⋆
        (ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs ⋆ R)) mv)
    (fun (v, ()) _ => h.cur_vars.toNat - v.toNat)
    (fun Js _ => by
      sym => fsteps_nogrp; ftactic => exact ⟨vs.tarjan_mark, hlen_t0, Nat.zero_le _, hm_c⟩)
    fun Js (v, ()) mv ⟨tmk, htlen, hv_le, hmv⟩ _ih => by
      by_cases hlt : v.toNat < h.cur_vars.toNat
      · have h2 : 2 * h.max_vars.toNat < 2 ^ 61 := by unfold dimacsBound at hmx_lt; omega
        have hlt_t : v.toNat < tmk.length := by omega
        have hnxt : (v + 1).toNat = v.toNat + 1 := by bv_omega
        sym =>
          fsteps_nogrp
          · ftactic => rw [hnxt]; omega
          · ftactic => exact ⟨tmk.set v.toNat 0#32, by simp [htlen], by rw [hnxt]; omega,
              by framecalc⟩
      · let vs' := vs.set .tarjan_mark tmk
        have hst1 := cg_coreState_set_arr hst (a := .tarjan_mark) (by decide) htlen
        have hlm1 : CongLitMarksClear h.max_vars.toNat vs'.lit_mark := by
          change CongLitMarksClear h.max_vars.toNat (vs'.get .lit_mark)
          rw [ArrVals.get_set_ne (a := .tarjan_mark) (b := .lit_mark) vs (by decide) tmk]
          exact hlm
        have hm1 : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs' ⋆ R) mv := by
          rw [cg_carve_tmk]
          have h1 : vs'.tarjan_mark = tmk := ArrVals.get_set_self vs .tarjan_mark tmk
          have h2 : ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs' =
              ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs :=
            ArrSet.congr_vals fun b hb => by
              have hf := (List.mem_filter.mp hb).2
              simp only [decide_eq_true_eq] at hf
              exact ArrVals.get_set_ne (a := .tarjan_mark) vs
                (fun he => hf (by subst he; decide)) tmk
          rw [h1, h2]; framecalc
        sym =>
          fsteps_nogrp
          ftactic =>
            have hst2 := cg_coreState_with_ant_res hst1 0#64 0#64
            have hhdr_eq : ((h.set_res_sz 0#64).set_ant_sz 0#64) =
                (h.set_ant_sz 0#64).set_res_sz 0#64 := rfl
            refine hk ((h.set_ant_sz 0#64).set_res_sz 0#64) vs' _ rfl hst2 hlm1 ?_
            rw [ArrSet.congr_hdr (h := (h.set_ant_sz 0#64).set_res_sz 0#64) (h' := h) rfl]
            rw [← hhdr_eq]; fold_pk; framecalc

/-! ## 3. `do_bin_rebuild` Scan (`kissat_congruence_find` loop) -/

@[expose] public def cg_find_rebuild_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [.bool, i64]) (cv pRepr pVals : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js1 => .cons (fun p =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.1, (.var cv, ()))⟩ fun c =>
    .jnz (.var c.1)
      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1 =>
       .let_ ⟨.shl i64, (.var p.1, (.var s1.1, ()))⟩ fun sh =>
       .let_ ⟨.trunc 64 32, (.var sh.1, ())⟩ fun lit =>
       .group (sig := [[]]) (fun _Js2 => .cons (fun _ =>
         .let_ ⟨.add i64, (.var p.1, (.imm 1, ()))⟩ fun nxt =>
         .jump Js1.1 (.var nxt.1, ())) .nil)
       fun Js2 =>
       .let_ ⟨.zext 32 64, (.var lit.1, ())⟩ fun zl =>
       .let_ ⟨.add i64, (.var pVals, (.var zl.1, ()))⟩ fun av =>
       .load i8 (.var av.1) fun v =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
       .let_ ⟨.sext 8 32, (.var v, ())⟩ fun sv =>
       .let_ ⟨.sext 8 32, (.var z8.1, ())⟩ fun sz =>
       .let_ ⟨.cmp .eq i32 .bool rfl, (.var sv.1, (.var sz.1, ()))⟩ fun cv0 =>
       .jnz (.var cv0.1)
         (.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
            (.var pRepr, (.var lit.1, ())) fun r =>
          .let_ ⟨.cmp .ne i32 .bool rfl, (.var r.1, (.var lit.1, ()))⟩ fun cne =>
          .jnz (.var cne.1) (.jump J_out (.imm true, (.var p.1, ()))) (.jump Js2.1 ()))
         (.jump Js2.1 ()))
      (.jump J_out (.imm false, (.var p.1, ())))) .nil)
  fun Js => .jump Js.1 (.imm 0, ())

private theorem cg_find_rebuild_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {J_out : Cont [.bool, i64]}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ (do_br : Bool) (v_end : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 h vs0 vs' →
      CongLitMarksClear h.max_vars.toNat vs'.lit_mark →
      (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs' ⋆ R) m' → J_out (do_br, v_end, ()) m') :
    wp Γ Q X (cg_find_rebuild_expr J_out h0.cur_vars h0.repr h0.values) m := by
  have hcv_e : h0.cur_vars = h.cur_vars := hst.hdr.cur_vars.symm
  have hrp_e : h0.repr = h.repr := (congrArg FullHdrCfg.repr hst.hdr.cfg).symm
  have hva_e : h0.values = h.values := (congrArg FullHdrCfg.values hst.hdr.cfg).symm
  rw [hcv_e, hrp_e, hva_e]
  unfold cg_find_rebuild_expr
  have hcv_lt : h.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hst.core.bounds.cur_vars_le hst.core.bounds.max_vars_lt
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) mv => ∃ vsa : ArrVals, v.toNat ≤ h.cur_vars.toNat ∧
      CongCoreState F0 F_cur congAllArrs h0 h vs0 vsa ∧
      CongLitMarksClear h.max_vars.toNat vsa.lit_mark ∧
      (Eq (h.At hp) ⋆ ArrSet h congAllArrs vsa ⋆ R) mv)
    (fun (v, ()) _ => h.cur_vars.toNat - v.toNat)
    (fun Js _ => by sym => fsteps_nogrp; ftactic => exact ⟨vs, Nat.zero_le _, hst, hlm, hm⟩)
    fun Js (v, ()) mv ⟨vsa, hv_le, hsta, hlma, hmv⟩ ih => by
      by_cases hlt : v.toNat < h.cur_vars.toNat
      · have hv_lt30 : v.toNat < 2 ^ 30 := by unfold dimacsBound at hcv_lt; omega
        have hlit_n : (BitVec.setWidth 32 (v <<< BitVec.signExtend 64 1#32)).toNat =
            2 * v.toNat := by
          rw [cg_bv64_sext_one, BitVec.toNat_setWidth, cg_bv64_shl1_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hlit_lt : (BitVec.setWidth 32 (v <<< BitVec.signExtend 64 1#32)).toNat <
            2 * h.cur_vars.toNat := by omega
        have hva_len : vsa.values.length = 2 * h.max_vars.toNat :=
          hsta.arr_lens .values (by decide)
        have hzl_lt : (BitVec.setWidth 64
            (BitVec.setWidth 32 (v <<< BitVec.signExtend 64 1#32))).toNat <
            vsa.values.length := by
          rw [BitVec.toNat_setWidth, hlit_n, Nat.mod_eq_of_lt (by omega), hva_len]
          have := hsta.core.bounds.cur_vars_le; omega
        have hm_vr : (Eq (h.At hp) ⋆ array (t := i8) h.values vsa.values ⋆
            array (t := i32) h.repr vsa.repr ⋆
            (ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vsa ⋆ R)) mv := by
          rw [cg_carve_vals_repr] at hmv; framecalc
        have hnxt : (v + 1).toNat = v.toNat + 1 := by bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [])
              (fun () m2 => ∃ vsb : ArrVals, CongCoreState F0 F_cur congAllArrs h0 h vs0 vsb ∧
                CongLitMarksClear h.max_vars.toNat vsb.lit_mark ∧
                (Eq (h.At hp) ⋆ ArrSet h congAllArrs vsb ⋆ R) m2)
              (fun _ () m2 ⟨vsb, hstb, hlmb, hm2⟩ => by
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hnxt]; omega
                  · ftactic => exact ⟨vsb, by rw [hnxt]; omega, hstb, hlmb, hm2⟩)
              fun Js2 hJs2 => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      c0_hcall hFind
                      refine ⟨F_cur, 2 * h.cur_vars.toNat, vsa.repr,
                        Eq (h.At hp) ⋆ array (t := i8) h.values vsa.values ⋆
                          (ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vsa ⋆ R),
                        hsta.repr_inv, hlit_lt, by clear hmv; framecalc,
                        fun r repr' m' hlen' hrepr' _ _ _ hm' => ?_⟩
                      let vsb := vsa.set .repr repr'
                      have hstb := cg_coreState_set_repr hsta hlen' hrepr'
                      have hlmb : CongLitMarksClear h.max_vars.toNat vsb.lit_mark := by
                        change CongLitMarksClear h.max_vars.toNat (vsb.get .lit_mark)
                        rw [ArrVals.get_set_ne (a := .repr) (b := .lit_mark) vsa (by decide) repr']
                        exact hlma
                      have hmb : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vsb ⋆ R) m' := by
                        rw [cg_carve_vals_repr]
                        have h1 : vsb.values = vsa.values :=
                          ArrVals.get_set_ne (a := .repr) (b := .values) vsa (by decide) repr'
                        have h2 : vsb.repr = repr' := ArrVals.get_set_self vsa .repr repr'
                        have h3 : ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vsb =
                            ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vsa :=
                          ArrSet.congr_vals fun b hb => by
                            have hf := (List.mem_filter.mp hb).2
                            simp only [decide_eq_true_eq] at hf
                            exact ArrVals.get_set_ne (a := .repr) vsa
                              (fun he => hf (by subst he; decide)) repr'
                        rw [h1, h2, h3]; exact sep_cast hm' (by ac_rfl)
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJ true v vsb m' hstb hlmb hmb
                        · ftactic => exact ⟨vsb, hstb, hlmb, hmb⟩
                  · ftactic => exact ⟨vsa, hsta, hlma, hmv⟩
      · sym => fsteps_nogrp; ftactic => exact hJ false v vsa mv hsta hlma hmv

/-! ## 4. Buffer Selection + `kissat_cong_save_clear_bins` -/

@[expose] public def cg_save_bins_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [.bool, i64, i64, i64]) (hp null_p : V i64) (do_br : V .bool) : Expr V L [i64] :=
  let ld64 (off : BitVec 64) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun a => .load i64 (.var a.1) k
  .jnz (.var do_br)
    (ld64 504 fun nb =>
     .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1 =>
     .let_ ⟨.shl i64, (.var nb, (.var s1.1, ()))⟩ fun sh =>
     .let_ ⟨.add i64, (.var sh.1, (.imm 4, ()))⟩ fun need =>
     .group (sig := [[i64, i64]]) (fun _Jb => .cons (fun pbuf =>
       .group (sig := [[.bool, i64]]) (fun _Jc => .cons (fun pc =>
         .jump J_out (.var pc.1, (.var pbuf.1, (.var pbuf.2.1, (.var pc.2.1, ()))))) .nil)
       fun Jc =>
       .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun z0 =>
       .let_ ⟨.cmp .ne i64 .bool rfl, (.var pbuf.1, (.var z0.1, ()))⟩ fun cnz =>
       .jnz (.var cnz.1)
         (.call (as := [i64, i64, i64]) (bs := [i64]) "kissat_cong_save_clear_bins"
            (.var hp, (.var pbuf.1, (.var pbuf.2.1, ()))) fun r =>
          .jump Jc.1 (.var do_br, (.var r.1, ())))
         (.jump Jc.1 (.imm false, (.imm 0, ())))) .nil)
     fun Jb =>
     .group (sig := [[]]) (fun _Jfb => .cons (fun _ =>
       .group (sig := [[i64, i64]]) (fun _Jr => .cons (fun pr =>
         .jump Jb.1 (.var pr.1, (.var pr.2.1, ()))) .nil)
       fun Jr =>
       ld64 440 fun rcap =>
       .let_ ⟨.cmp .uge i64 .bool rfl, (.var rcap, (.var need.1, ()))⟩ fun cr =>
       .jnz (.var cr.1)
         (ld64 424 fun rptr => ld64 440 fun rcap2 => .jump Jr.1 (.var rptr, (.var rcap2, ())))
         (.group (sig := [[i64, i64]]) (fun _Jw => .cons (fun pw =>
            .jump Jr.1 (.var pw.1, (.var pw.2.1, ()))) .nil)
          fun Jw =>
          ld64 768 fun mv =>
          .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1b =>
          .let_ ⟨.shl i64, (.var mv, (.var s1b.1, ()))⟩ fun mv2 =>
          .let_ ⟨.cmp .uge i64 .bool rfl, (.var mv2.1, (.var need.1, ()))⟩ fun cw =>
          .jnz (.var cw.1)
            (ld64 848 fun wptr => ld64 768 fun mv' =>
             .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1c =>
             .let_ ⟨.shl i64, (.var mv', (.var s1c.1, ()))⟩ fun mv2' =>
             .jump Jw.1 (.var wptr, (.var mv2'.1, ())))
            (.jump Jw.1 (.var null_p, (.imm 0, ()))))) .nil)
     fun Jfb =>
     ld64 32 fun acap => ld64 48 fun alen =>
     .let_ ⟨.cmp .ugt i64 .bool rfl, (.var acap, (.var alen, ()))⟩ fun cgt =>
     .jnz (.var cgt.1)
       (ld64 32 fun acap2 => ld64 48 fun alen2 =>
        .let_ ⟨.sub i64, (.var acap2, (.var alen2, ()))⟩ fun rem =>
        .let_ ⟨.cmp .uge i64 .bool rfl, (.var rem.1, (.var need.1, ()))⟩ fun cge =>
        .jnz (.var cge.1)
          (ld64 112 fun aptr => ld64 48 fun alen3 =>
           .let_ ⟨.mul i64, (.var alen3, (.imm 4, ()))⟩ fun off =>
           .let_ ⟨.add i64, (.var aptr, (.var off.1, ()))⟩ fun bp =>
           ld64 32 fun acap3 => ld64 48 fun alen4 =>
           .let_ ⟨.sub i64, (.var acap3, (.var alen4, ()))⟩ fun rem2 =>
           .jump Jb.1 (.var bp.1, (.var rem2.1, ())))
          (.jump Jfb.1 ()))
       (.jump Jfb.1 ()))
    (.jump J_out (.var do_br, (.var null_p, (.imm 0, (.imm 0, ())))))

private theorem cg_save_bins_call_wp (Γ : Env)
    (hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp bp bcap : BitVec 64} {kind : CgBinBufKind} {J : Cont [.bool, i64]}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hkind : match kind with
      | .arenaTail => bp = h.arena + h.arena_len * 4#64 ∧
          h.arena_len.toNat + bcap.toNat ≤ h.arena_cap.toNat
      | .redRefs => bp = h.red_refs ∧ bcap.toNat ≤ h.red_cap.toNat
      | .workStk1 => bp = h.work_stk1 ∧ bcap.toNat ≤ 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ h' vs' nb m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CgBinBufState F_cur true bp bcap nb h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → J (true, nb, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "kissat_cong_save_clear_bins"
      (.var hp, (.var bp, (.var bcap, ()))) fun r => .jump J (.var true, (.var r.1, ()))) m := by
  have hsub_s : ∀ a ∈ congSaveClearBinsArrs, a ∈ congAllArrs := by decide
  have hvs : CongValsSound F_cur h.cur_vars.toNat vs.values :=
    cg_congValsSound_of_core hst.core.witness hst.core.cur_level_zero
  have hwb : WatchHdrBounds h := cg_watchHdrBounds_of_denseHdr hst.core.bounds
  have hsave_post : ∀ (b : ArrayFieldTag)
      (hb : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag))
      (hb_ty : Val b.elemTy = BitVec 32)
      (nb nb_bin' oom' : BitVec 64) (wv' : List (BitVec 32)) (lm' : List (BitVec 8))
      (bs : List (BitVec 32)) (m' : Mem 64),
      let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
      let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
      let vs1 := (vs.set .watch_vec wv').set .lit_mark lm'
      let vs' := vs1.set b (hb_ty ▸ bs)
      bs.length = expectedArrLen h b →
      (b = .arena → ∀ idx < h.arena_len.toNat, bs[idx]? = vs.arena[idx]?) →
      ArrLensOk h' congSaveClearBinsArrs vs1 →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs.arena vs1.watch_vec vs1.watch_stk →
      CongLitMarksClear h'.max_vars.toNat vs1.lit_mark →
      (Eq (h'.At hp) ⋆ ArrSet h' congSaveClearBinsArrs vs1 ⋆
        array (t := i32) (b.ptr h) bs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs ⋆ R) m' →
      CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' ∧
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark ∧
        (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' := by
    intro b hb hb_ty nb nb_bin' oom' wv' lm' bs m' wlen' h' vs1 vs' hbl har_p hlen1 hmw1 hlm1 hm'
    have hwv1 : vs1.watch_vec = wv' := by
      have h1 : vs1.get .watch_vec = (vs.set .watch_vec wv').get .watch_vec :=
        ArrVals.get_set_ne (a := .lit_mark) (b := .watch_vec) (vs.set .watch_vec wv')
          (by decide) lm'
      exact h1.trans (ArrVals.get_set_self vs .watch_vec wv')
    have hws1 : vs1.watch_stk = vs.watch_stk :=
      (ArrVals.get_set_ne (a := .lit_mark) (b := .watch_stk) _ (by decide) lm').trans
        (ArrVals.get_set_ne (a := .watch_vec) (b := .watch_stk) vs (by decide) wv')
    have hmw1' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat h.dense_mode
        vs.arena wv' vs.watch_stk := by
      rw [← hwv1, ← hws1]; exact hmw1
    have hst' := cg_coreState_of_saveBins hst hb hb_ty hbl har_p hlen1 hmw1'
    have hlm' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark := by
      change CongLitMarksClear h'.max_vars.toNat (vs'.get .lit_mark)
      have hb_ne_lm : (.lit_mark : ArrayFieldTag) ≠ b := by
        rcases List.mem_cons.mp hb with rfl | hb2
        · decide
        · rcases List.mem_cons.mp hb2 with rfl | hb3
          · decide
          · rcases List.mem_cons.mp hb3 with rfl | hb4
            · decide
            · cases hb4
      rw [ArrVals.get_set_ne vs1 hb_ne_lm]; exact hlm1
    have hcfg : h.CfgEq h' := rfl
    have hm_all : (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' := by
      rw [cg_carve_saveBins_with h' vs' b hb]
      have h1 : ArrSet h' congSaveClearBinsArrs vs' = ArrSet h' congSaveClearBinsArrs vs1 :=
        ArrSet.congr_vals fun a ha => ArrVals.get_set_ne vs1 (by
          intro he; subst he
          rcases List.mem_cons.mp hb with rfl | hb2
          · revert ha; decide
          · rcases List.mem_cons.mp hb2 with rfl | hb3
            · revert ha; decide
            · rcases List.mem_cons.mp hb3 with rfl | hb4
              · revert ha; decide
              · cases hb4) _
      have h2 : arrAtom h' b vs' = array (t := i32) (b.ptr h) bs := by
        rcases List.mem_cons.mp hb with rfl | hb2
        · have hty : hb_ty = rfl := Subsingleton.elim _ _; subst hty
          dsimp only [arrAtom, ArrayFieldTag.ptr, vs']
          rw [show (vs1.set .arena bs).arena = bs from ArrVals.get_set_self vs1 .arena bs]; rfl
        · rcases List.mem_cons.mp hb2 with rfl | hb3
          · have hty : hb_ty = rfl := Subsingleton.elim _ _; subst hty
            dsimp only [arrAtom, ArrayFieldTag.ptr, vs']
            rw [show (vs1.set .red_refs bs).red_refs = bs from
              ArrVals.get_set_self vs1 .red_refs bs]; rfl
          · rcases List.mem_cons.mp hb3 with rfl | hb4
            · have hty : hb_ty = rfl := Subsingleton.elim _ _; subst hty
              dsimp only [arrAtom, ArrayFieldTag.ptr, vs']
              rw [show (vs1.set .work_stk1 bs).work_stk1 = bs from
                ArrVals.get_set_self vs1 .work_stk1 bs]; rfl
            · cases hb4
      have h3 : ArrSet h' (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs' =
          ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs := by
        have h3a : ArrSet h' (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs' =
            ArrSet h' (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs :=
          ArrSet.congr_vals fun a ha => by
            have hf := (List.mem_filter.mp ha).2
            simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton, not_or] at hf
            have hne_b : a ≠ b := hf.2
            have hne_lm : a ≠ .lit_mark := fun he => hf.1 (by subst he; decide)
            have hne_wv : a ≠ .watch_vec := fun he => hf.1 (by subst he; decide)
            exact (ArrVals.get_set_ne _ hne_b _).trans
              ((ArrVals.get_set_ne _ hne_lm _).trans (ArrVals.get_set_ne _ hne_wv _))
        exact h3a.trans (ArrSet.congr_hdr (h := h) (h' := h') rfl).symm
      rw [h1, h2, h3]; exact sep_cast hm' (by ac_rfl)
    exact ⟨hst', hlm', hm_all⟩
  cases kind with
  | arenaTail =>
    obtain ⟨hbp, hcap⟩ := hkind; subst hbp
    have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
    have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
      rw [har_len]; exact hst.core.bounds.arena_len_le
    have hbuf_lt : (vs.arena.drop h.arena_len.toNat).length < 2 ^ 61 := by
      have h2 := hst.core.bounds.arena_cap_lt; unfold dimacsBound at h2; simp [har_len]; omega
    have hcap_le : bcap.toNat ≤ (vs.arena.drop h.arena_len.toNat).length := by
      simp [har_len]; omega
    have hm_c : (Eq (h.At hp) ⋆ ArrSet h congSaveClearBinsArrs vs ⋆
        array (t := i32) (h.arena + h.arena_len * 4#64) (vs.arena.drop h.arena_len.toNat) ⋆
        (array (t := i32) h.arena (vs.arena.take h.arena_len.toNat) ⋆
         ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.arena])) vs ⋆ R)) m := by
      rw [cg_carve_saveBins_with h vs .arena (by decide)] at hm
      dsimp only [arrAtom] at hm
      rw [cg_array_split_arena hal_le] at hm; framecalc
    c0_hcall hSave
    refine ⟨F_cur, h, vs, vs.arena, vs.arena.drop h.arena_len.toNat,
      array (t := i32) h.arena (vs.arena.take h.arena_len.toNat) ⋆
        ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.arena])) vs ⋆ R,
      hwb, hst.core.bounds.arena_cap_lt, hst.core.bounds.arena_len_le,
      (fun _ ha => hst.arr_lens _ (hsub_s _ ha)), hst.core.witness.watches, hvs, hlm,
      hst.core.cur_level_zero, hcap_le, hbuf_lt, hm_c,
      fun nb nb_bin' oom' wv' lm' buf' m' hlen1 hmw1 hlm1 hblen hnb_le hnb_ev hnb_ent hm' => ?_⟩
    let ar' := vs.arena.take h.arena_len.toNat ++ buf'
    have har'_len : ar'.length = expectedArrLen h .arena := by
      simp [ar', List.length_take_of_le hal_le, hblen, har_len]; exact Nat.add_sub_of_le (by omega)
    have har'_pre : ∀ idx < h.arena_len.toNat, ar'[idx]? = vs.arena[idx]? := fun idx hidx => by
      dsimp only [ar']
      rw [List.getElem?_append_left (by rw [List.length_take_of_le hal_le]; exact hidx),
        List.getElem?_take_of_lt hidx]
    have har'_drop : ar'.drop h.arena_len.toNat = buf' := by
      dsimp only [ar']
      rw [List.drop_append, List.length_take_of_le hal_le, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by rw [List.length_take_of_le hal_le]; exact Nat.le_refl _),
        List.nil_append]
    have hm_ar' : (Eq (((((h.set_wlen (if 0 < h.wcap.toNat then 1#64 else 0#64)).set_wusable
        0#64).set_num_binary nb_bin').set_oom oom').At hp) ⋆
        ArrSet ((((h.set_wlen (if 0 < h.wcap.toNat then 1#64 else 0#64)).set_wusable
          0#64).set_num_binary nb_bin').set_oom oom') congSaveClearBinsArrs
          ((vs.set .watch_vec wv').set .lit_mark lm') ⋆
        array (t := i32) h.arena ar' ⋆
        ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.arena])) vs ⋆ R) m' := by
      have htake_eq : ar'.take h.arena_len.toNat = vs.arena.take h.arena_len.toNat := by
        dsimp only [ar']
        rw [List.take_append, List.length_take_of_le hal_le, Nat.sub_self, List.take_zero,
          List.append_nil, List.take_take, Nat.min_self]
      rw [cg_array_split_arena (by rw [har'_len]; exact hst.core.bounds.arena_len_le),
        htake_eq, har'_drop]; framecalc
    obtain ⟨hst', hlm', hm_all⟩ := hsave_post .arena (by decide) rfl nb nb_bin' oom' wv' lm' ar'
      m' har'_len (fun _ => har'_pre) hlen1 hmw1 hlm1 hm_ar'
    refine hJ _ _ nb m' hst' hlm' ?_ hm_all
    simp only [CgBinBufState, ↓reduceIte]
    refine ⟨hnb_le, hnb_ev, .arenaTail, rfl, hcap, ?_⟩
    have har_v : (((vs.set .watch_vec wv').set .lit_mark lm').set .arena ar').arena = ar' :=
      ArrVals.get_set_self _ .arena ar'
    rw [har_v]
    change CgBinBufInv F_cur h.cur_vars.toNat nb.toNat (ar'.drop h.arena_len.toNat)
    rw [har'_drop]
    exact ⟨by omega, hnb_ev, hnb_ent⟩
  | redRefs =>
    obtain ⟨hbp, hcap⟩ := hkind; subst hbp
    have hrr_len : vs.red_refs.length = h.red_cap.toNat := hst.arr_lens .red_refs (by decide)
    have hbuf_lt : vs.red_refs.length < 2 ^ 61 := by
      have hrc := hst.core.caps.red_cap_lt; unfold dimacsBound at hrc; omega
    have hm_c : (Eq (h.At hp) ⋆ ArrSet h congSaveClearBinsArrs vs ⋆
        array (t := i32) h.red_refs vs.red_refs ⋆
        (ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.red_refs])) vs ⋆ R)) m := by
      rw [cg_carve_saveBins_with h vs .red_refs (by decide)] at hm
      dsimp only [arrAtom] at hm; framecalc
    c0_hcall hSave
    refine ⟨F_cur, h, vs, vs.arena, vs.red_refs,
      ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.red_refs])) vs ⋆ R,
      hwb, hst.core.bounds.arena_cap_lt, hst.core.bounds.arena_len_le,
      (fun _ ha => hst.arr_lens _ (hsub_s _ ha)), hst.core.witness.watches, hvs, hlm,
      hst.core.cur_level_zero, by omega, hbuf_lt, hm_c,
      fun nb nb_bin' oom' wv' lm' buf' m' hlen1 hmw1 hlm1 hblen hnb_le hnb_ev hnb_ent hm' => ?_⟩
    obtain ⟨hst', hlm', hm_all⟩ := hsave_post .red_refs (by decide) rfl nb nb_bin' oom' wv' lm'
      buf' m' (hblen.trans hrr_len) (fun h => by cases h) hlen1 hmw1 hlm1
      (by dsimp only [ArrayFieldTag.ptr]; framecalc)
    refine hJ _ _ nb m' hst' hlm' ?_ hm_all
    simp only [CgBinBufState, ↓reduceIte]
    refine ⟨hnb_le, hnb_ev, .redRefs, rfl, hcap, ?_⟩
    have hv : (((vs.set .watch_vec wv').set .lit_mark lm').set .red_refs buf').red_refs = buf' :=
      ArrVals.get_set_self _ .red_refs buf'
    rw [hv]; exact ⟨by omega, hnb_ev, hnb_ent⟩
  | workStk1 =>
    obtain ⟨hbp, hcap⟩ := hkind; subst hbp
    have hw1_len : vs.work_stk1.length = 2 * h.max_vars.toNat :=
      hst.arr_lens .work_stk1 (by decide)
    have hbuf_lt : vs.work_stk1.length < 2 ^ 61 := by
      have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx; omega
    have hm_c : (Eq (h.At hp) ⋆ ArrSet h congSaveClearBinsArrs vs ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        (ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.work_stk1])) vs ⋆ R)) m := by
      rw [cg_carve_saveBins_with h vs .work_stk1 (by decide)] at hm
      dsimp only [arrAtom] at hm; framecalc
    c0_hcall hSave
    refine ⟨F_cur, h, vs, vs.arena, vs.work_stk1,
      ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [.work_stk1])) vs ⋆ R,
      hwb, hst.core.bounds.arena_cap_lt, hst.core.bounds.arena_len_le,
      (fun _ ha => hst.arr_lens _ (hsub_s _ ha)), hst.core.witness.watches, hvs, hlm,
      hst.core.cur_level_zero, by omega, hbuf_lt, hm_c,
      fun nb nb_bin' oom' wv' lm' buf' m' hlen1 hmw1 hlm1 hblen hnb_le hnb_ev hnb_ent hm' => ?_⟩
    obtain ⟨hst', hlm', hm_all⟩ := hsave_post .work_stk1 (by decide) rfl nb nb_bin' oom' wv' lm'
      buf' m' (hblen.trans hw1_len) (fun h => by cases h) hlen1 hmw1 hlm1
      (by dsimp only [ArrayFieldTag.ptr]; framecalc)
    refine hJ _ _ nb m' hst' hlm' ?_ hm_all
    simp only [CgBinBufState, ↓reduceIte]
    refine ⟨hnb_le, hnb_ev, .workStk1, rfl, hcap, ?_⟩
    have hv : (((vs.set .watch_vec wv').set .lit_mark lm').set .work_stk1 buf').work_stk1 =
        buf' := ArrVals.get_set_self _ .work_stk1 buf'
    rw [hv]; exact ⟨by omega, hnb_ev, hnb_ent⟩

private def CgBufSpec (h : FullHdr) (bp bcap : BitVec 64) : Prop :=
  (bp = 0#64) ∨ ∃ kind : CgBinBufKind,
    match kind with
    | .arenaTail => bp = h.arena + h.arena_len * 4#64 ∧
        h.arena_len.toNat + bcap.toNat ≤ h.arena_cap.toNat
    | .redRefs => bp = h.red_refs ∧ bcap.toNat ≤ h.red_cap.toNat
    | .workStk1 => bp = h.work_stk1 ∧ bcap.toNat ≤ 2 * h.max_vars.toNat

private theorem cg_save_bins_wp (Γ : Env)
    (hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {do_br : Bool} {J_out : Cont [.bool, i64, i64, i64]}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ (do_br' : Bool) (bp bcap nb : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CgBinBufState F_cur do_br' bp bcap nb h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' →
      J_out (do_br', bp, bcap, nb, ()) m') :
    wp Γ Q X (cg_save_bins_expr J_out hp (BitVec.signExtend 64 0#32) do_br) m := by
  unfold cg_save_bins_expr
  by_cases hbr : do_br = true
  · subst hbr
    have hse0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
    have hse1 : BitVec.signExtend 64 1#32 = 1#64 := by decide
    have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hst.core.bounds.max_vars_lt
    have hmv2 : (h.max_vars <<< (1 : Nat)).toNat = 2 * h.max_vars.toNat := by
      rw [show (h.max_vars <<< (1 : Nat)) = h.max_vars <<< 1#64 from rfl]
      exact cg_bv64_shl1_lt (by unfold dimacsBound at hmx_lt; omega)
    have hsub : (h.arena_cap - h.arena_len).toNat =
        h.arena_cap.toNat - h.arena_len.toNat :=
      cg_bv64_sub_toNat hst.core.bounds.arena_len_le
    have hbuf_red : CgBufSpec h h.red_refs h.red_cap :=
      Or.inr ⟨.redRefs, rfl, Nat.le_refl _⟩
    have hbuf_w1 : CgBufSpec h h.work_stk1 (h.max_vars <<< (1 : Nat)) :=
      Or.inr ⟨.workStk1, rfl, by rw [hmv2]; exact Nat.le_refl _⟩
    have hbuf_ar : CgBufSpec h (h.arena + h.arena_len * 4#64) (h.arena_cap - h.arena_len) :=
      Or.inr ⟨.arenaTail, rfl, by have := hst.core.bounds.arena_len_le; omega⟩
    have hbuf_null : CgBufSpec h (BitVec.signExtend 64 0#32) 0#64 :=
      Or.inl hse0
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64, i64])
          (fun (bp, bcap, ()) mb => mb = m ∧ CgBufSpec h bp bcap)
          (fun _ (bp, bcap, ()) mb hmb => by
            rcases hmb with ⟨rfl, hspec⟩
            refine wp_join_group (ts := [.bool, i64])
              (fun (dbr, nb, ()) mc => ∃ hc vsc, CongCoreState F0 F_cur congAllArrs h0 hc vs0 vsc ∧
                CongLitMarksClear hc.max_vars.toNat vsc.lit_mark ∧
                CgBinBufState F_cur dbr bp bcap nb hc vsc ∧
                (Eq (hc.At hp) ⋆ ArrSet hc congAllArrs vsc ⋆ R) mc)
              (fun _ (dbr, nb, ()) mc hmc => by
                rcases hmc with ⟨hc, vsc, hstc, hlmc, hbsc, hmc⟩
                exact hJ dbr bp bcap nb hc vsc mc hstc hlmc hbsc hmc)
              fun Jc hJc => by
                by_cases hnz : bp ≠ 0#64
                · rcases hspec with hz | ⟨kind, hk⟩
                  · exact absurd hz hnz
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact cg_save_bins_call_wp Γ hSave hst hlm hk hm
                          fun h' vs' nb m' hst' hlm' hbs' hm' =>
                            hJc (true, nb, ()) m' ⟨h', vs', hst', hlm', hbs', hm'⟩
                · have hbp0 : bp = 0#64 := Classical.not_not.mp hnz
                  subst hbp0
                  sym => fsteps_nogrp; ftactic => exact ⟨h, vs, hst, hlm, trivial, hm⟩)
          fun Jb hJb => by
            refine wp_join_group (ts := []) (fun () mb => mb = m)
              (fun _ () mb hmb => by
                subst mb
                rw [Blocks.get_here]; dsimp only
                refine wp_join_group (ts := [i64, i64])
                  (fun (bp, bcap, ()) mc => mc = m ∧ CgBufSpec h bp bcap)
                  (fun _ (bp, bcap, ()) mc hmc => by exact hJb (bp, bcap, ()) mc hmc)
                  fun Jr hJr => by
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, hbuf_red⟩
                      · ftactic =>
                          refine wp_join_group (ts := [i64, i64])
                            (fun (bp, bcap, ()) mc => mc = m ∧ CgBufSpec h bp bcap)
                            (fun _ (bp, bcap, ()) mc hmc => by exact hJr (bp, bcap, ()) mc hmc)
                            fun Jw hJw => by
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, hbuf_w1⟩
                                · ftactic => exact ⟨rfl, hbuf_null⟩)
              fun Jfb hJfb => by
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, hbuf_ar⟩
                  · ftactic => rfl
                  · ftactic => rfl
  · have hbrf : do_br = false := Bool.eq_false_iff.mpr hbr; subst hbrf
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ false (BitVec.signExtend 64 0#32) 0#64 0#64 h vs m hst hlm trivial hm

/-! ## 5. Post-Restore `eq_cnt` Loop, Optional `flush_binary_watches`, and Final Return -/

@[expose] public def cg_post_restore_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv pRepr pTmk pVals : V i64) (do_br : V .bool) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _Jret => .cons (fun _ =>
    cg_clr_tmk_expr hp cv pTmk
      (.group (sig := [[i64]]) (fun _Jr => .cons (fun p => .ret (.var p.1, ())) .nil)
       fun Jr =>
       .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun a =>
       .load i64 (.var a.1) fun inc =>
       .let_ ⟨.cmp .ne i64 .bool rfl, (.var inc, (.imm 0, ()))⟩ fun c =>
       .jnz (.var c.1) (.jump Jr.1 (.imm 20, ())) (.jump Jr.1 (.imm 1, ())))) .nil)
  fun Jret =>
  .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun ainc =>
  .load i64 (.var ainc.1) fun inc =>
  .let_ ⟨.cmp .eq i64 .bool rfl, (.var inc, (.imm 0, ()))⟩ fun cinc0 =>
  .jnz (.var cinc0.1)
    (.group (sig := [[i64, i64]]) (fun Js1 => .cons (fun p =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.2.1, (.var cv, ()))⟩ fun cvc =>
       .jnz (.var cvc.1)
         (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1 =>
          .let_ ⟨.shl i64, (.var p.2.1, (.var s1.1, ()))⟩ fun sh =>
          .let_ ⟨.trunc 64 32, (.var sh.1, ())⟩ fun lit =>
          .group (sig := [[i64]]) (fun _Js2 => .cons (fun peq =>
            .let_ ⟨.add i64, (.var p.2.1, (.imm 1, ()))⟩ fun vn =>
            .jump Js1.1 (.var peq.1, (.var vn.1, ()))) .nil)
          fun Js2 =>
          .let_ ⟨.zext 32 64, (.var lit.1, ())⟩ fun zl =>
          .let_ ⟨.add i64, (.var pVals, (.var zl.1, ()))⟩ fun av =>
          .load i8 (.var av.1) fun v =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
          .let_ ⟨.sext 8 32, (.var v, ())⟩ fun sv =>
          .let_ ⟨.sext 8 32, (.var z8.1, ())⟩ fun sz =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var sv.1, (.var sz.1, ()))⟩ fun cv0 =>
          .jnz (.var cv0.1)
            (.let_ ⟨.zext 32 64, (.var lit.1, ())⟩ fun zl2 =>
             .let_ ⟨.mul i64, (.var zl2.1, (.imm 4, ()))⟩ fun off =>
             .let_ ⟨.add i64, (.var pRepr, (.var off.1, ()))⟩ fun ar =>
             .load i32 (.var ar.1) fun rv =>
             .let_ ⟨.cmp .ne i32 .bool rfl, (.var rv, (.var lit.1, ()))⟩ fun cne =>
             .jnz (.var cne.1)
               (.let_ ⟨.add i64, (.var p.1, (.imm 1, ()))⟩ fun eq1 =>
                .jump Js2.1 (.var eq1.1, ()))
               (.jump Js2.1 (.var p.1, ())))
            (.jump Js2.1 (.var p.1, ())))
         (.let_ ⟨.add i64, (.var hp, (.imm 1072, ()))⟩ fun acc1 =>
          .load i64 (.var acc1.1) fun cc =>
          .let_ ⟨.add i64, (.var cc, (.var p.1, ()))⟩ fun cc' =>
          .let_ ⟨.add i64, (.var hp, (.imm 1072, ()))⟩ fun acc2 =>
          .store (t := i64) (.var cc'.1) (.var acc2.1)
          (.group (sig := [[]]) (fun _Jfl => .cons (fun _ => .jump Jret.1 ()) .nil)
           fun Jfl =>
           .let_ ⟨.cmp .ugt i64 .bool rfl, (.var p.1, (.imm 0, ()))⟩ fun cpos =>
           .jnz (.var cpos.1)
             (.jnz (.var do_br) (.jump Jfl.1 ())
               (.call (as := [i64]) (bs := []) "kissat_flush_binary_watches" (.var hp, ())
                  fun _ => .jump Jfl.1 ()))
             (.jump Jfl.1 ())))) .nil)
     fun Js1 => .jump Js1.1 (.imm 0, (.imm 0, ())))
    (.jump Jret.1 ())

private theorem cg_post_restore_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {do_br : Bool}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_post_restore_expr hp h0.cur_vars h0.repr h0.tarjan_mark h0.values do_br) m := by
  have hcv_e : h0.cur_vars = h.cur_vars := hst.hdr.cur_vars.symm
  have hrp_e : h0.repr = h.repr := (congrArg FullHdrCfg.repr hst.hdr.cfg).symm
  have hva_e : h0.values = h.values := (congrArg FullHdrCfg.values hst.hdr.cfg).symm
  unfold cg_post_restore_expr
  refine wp_join_group (ts := [])
    (fun () m1 => ∃ h1 vs1, CongCoreState F0 F_cur congAllArrs h0 h1 vs0 vs1 ∧
      CongLitMarksClear h1.max_vars.toNat vs1.lit_mark ∧
      (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs1 ⋆ R) m1)
    (fun _ () m1 ⟨h1, vs1, hst1, hlm1, hm1⟩ => by
      refine cg_clr_tmk_wp Γ hst1 hlm1 hm1 fun h2 vs2 m2 _ hst2 hlm2 hm2 => ?_
      refine wp_join_group (ts := [i64])
        (fun (r, ()) m3 => m3 = m2 ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
        (fun _ (r, ()) m3 ⟨hm3, hr, huns⟩ => by
          subst m3
          sym => fsteps_nogrp; ftactic => exact hQ r h2 vs2 m2 hst2 hlm2 hr huns hm2)
        fun Jr hJr => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ⟨rfl, Or.inr rfl, fun _ =>
                  hst2.core.witness.ext_sound.2 (hst2.core.witness.inconsistent_sound (by omega))⟩
            · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩)
    fun Jret hJret => by
      rw [hcv_e, hrp_e, hva_e]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcv_lt : h.cur_vars.toNat < 2 * dimacsBound :=
              Nat.lt_of_le_of_lt hst.core.bounds.cur_vars_le hst.core.bounds.max_vars_lt
            refine wp_loop_inv (ts := [i64, i64])
              (fun (_eq, v, ()) mv => mv = m ∧ v.toNat ≤ h.cur_vars.toNat)
              (fun (_eq, v, ()) _ => h.cur_vars.toNat - v.toNat)
              (fun Js1 _ => by sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩)
              fun Js1 (eq_cnt, v, ()) mv ⟨hmv, hv_le⟩ _ih => by
                subst mv
                by_cases hlt : v.toNat < h.cur_vars.toNat
                · have hv_lt30 : v.toNat < 2 ^ 30 := by unfold dimacsBound at hcv_lt; omega
                  have hlit_n : (BitVec.setWidth 32 (v <<< (1 : Nat))).toNat = 2 * v.toNat := by
                    rw [show (v <<< (1 : Nat)) = v <<< 1#64 from rfl, BitVec.toNat_setWidth,
                      cg_bv64_shl1_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hmx_ge : h.cur_vars.toNat ≤ h.max_vars.toNat := hst.core.bounds.cur_vars_le
                  have hva_len : vs.values.length = 2 * h.max_vars.toNat :=
                    hst.arr_lens .values (by decide)
                  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat :=
                    hst.arr_lens .repr (by decide)
                  have hzl_lt_v : (BitVec.setWidth 64
                      (BitVec.setWidth 32 (v <<< (1 : Nat)))).toNat < vs.values.length := by
                    rw [BitVec.toNat_setWidth, hlit_n, Nat.mod_eq_of_lt (by omega), hva_len]; omega
                  have hzl_lt_r : (BitVec.setWidth 64
                      (BitVec.setWidth 32 (v <<< (1 : Nat)))).toNat < vs.repr.length := by
                    rw [BitVec.toNat_setWidth, hlit_n, Nat.mod_eq_of_lt (by omega), hrp_len]; omega
                  have hm_vr : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                      array (t := i32) h.repr vs.repr ⋆
                      (ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vs ⋆ R)) m := by
                    rw [cg_carve_vals_repr] at hm; framecalc
                  clear hm
                  have hnxt : (v + 1).toNat = v.toNat + 1 := by bv_omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i64]) (fun (_eq', ()) m2 => m2 = m)
                        (fun _ (_eq', ()) m2 hm2 => by
                          subst m2
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hnxt]; omega
                            · ftactic => exact ⟨rfl, by rw [hnxt]; omega⟩)
                        fun Js2 _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => rfl
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      let h_cc := h.set_cong_cnt (h.cong_cnt + eq_cnt)
                      have hstc := cg_coreState_with_cong_cnt hst (h.cong_cnt + eq_cnt)
                      have hlmc : CongLitMarksClear h_cc.max_vars.toNat vs.lit_mark := hlm
                      refine wp_join_group (ts := [])
                        (fun () mf => ∃ hf vsf, CongCoreState F0 F_cur congAllArrs h0 hf vs0 vsf ∧
                          CongLitMarksClear hf.max_vars.toNat vsf.lit_mark ∧
                          (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) mf)
                        (fun _ () mf hf => hJret () mf hf)
                        fun Jfl hJfl => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine ⟨h_cc, vs, hstc, hlmc, ?_⟩
                                rw [ArrSet.congr_hdr (h := h_cc) (h' := h) rfl]
                                fold_pk; framecalc
                            · ftactic =>
                                have hsub_fl : ∀ a ∈ collectFlushArrs, a ∈ congAllArrs := by
                                  decide
                                c0_hcall hFlush
                                refine ⟨h_cc, F_cur, h_cc.arena_len.toNat, vs.arena, vs,
                                  ArrSet h_cc (congAllArrs.filter (· ∉ collectFlushArrs)) vs ⋆
                                    R,
                                  cg_watchHdrBounds_of_denseHdr hstc.core.bounds,
                                  (fun _ ha => hstc.arr_lens _ (hsub_fl _ ha)),
                                  hstc.core.witness.watches, ?_,
                                  fun wv' ws' wso' wl' wu' nb' mf hwb' hlen' hbo' hmf => ?_⟩
                                · refine sep_cast
                                    (P := Eq (h_cc.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R)
                                    (by fold_pk; framecalc) ?_
                                  rw [← ArrSet.congr_hdr (h := h_cc) (h' := h) rfl,
                                    cg_carve_flushBins]; ac_rfl
                                let hf := collectFlushHdr h_cc wl' wu' nb'
                                let vs_fb := ((vs.set .watch_vec wv').set .watch_stk ws').set
                                  .wsort wso'
                                let vsf := cgOverlay collectFlushArrs vs_fb vs
                                have hstf := cg_coreState_of_flushBins hstc hwb' hlen' hbo'
                                have hlmf : CongLitMarksClear hf.max_vars.toNat
                                    vsf.lit_mark := by
                                  change CongLitMarksClear hf.max_vars.toNat
                                    (vsf.get .lit_mark)
                                  rw [cgOverlay_not_mem (a := .lit_mark) (by decide)]
                                  exact hlmc
                                have hmf_all : (Eq (hf.At hp) ⋆
                                    ArrSet hf congAllArrs vsf ⋆ R) mf := by
                                  rw [cgOverlay_arrSet hsub_fl congAllArrs_nodup (by decide)]
                                  have hre : ArrSet hf
                                      (congAllArrs.filter (· ∉ collectFlushArrs)) vs =
                                      ArrSet h_cc
                                        (congAllArrs.filter (· ∉ collectFlushArrs)) vs :=
                                    ArrSet.congr_hdr (h := hf) (h' := h_cc) rfl
                                  rw [hre]; framecalc
                                exact hJfl () mf ⟨hf, vsf, hstf, hlmf, hmf_all⟩
                            · ftactic =>
                                refine ⟨h_cc, vs, hstc, hlmc, ?_⟩
                                rw [ArrSet.congr_hdr (h := h_cc) (h' := h) rfl]
                                fold_pk; framecalc
        · ftactic => exact ⟨h, vs, hst, hlm, hm⟩

/-! ## 6. Complete V2 Tail Expression & WP Proof -/

@[expose] public def cg_tail_v2_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim cv pRepr pTmk pVals : V i64) (early20 : V .bool) : Expr V L [i64] :=
  .jnz (.var early20)
    (cg_clr_tmk_expr hp cv pTmk (.ret (.imm 20, ())))
    (.group (sig := [[.bool, i64]]) (fun _Jfr => .cons (fun pfr =>
       .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun null_p =>
       .group (sig := [[.bool, i64, i64, i64]]) (fun _Jsb => .cons (fun psb =>
         .call (as := [i64, i64]) (bs := [i64]) "kissat_congruence_forward_subsume"
           (.var hp, (.var tick_lim, ())) fun rfwd =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var rfwd.1, (.imm 20, ()))⟩ fun cf20 =>
         .jnz (.var cf20.1)
           (.group (sig := [[]]) (fun _Jr20 => .cons (fun _ =>
              cg_clr_tmk_expr hp cv pTmk (.ret (.imm 20, ()))) .nil)
            fun Jr20 =>
            .jnz (.var psb.1)
              (.call (as := [i64, i64, i64]) (bs := []) "kissat_cong_restore_bins"
                 (.var hp, (.var psb.2.1, (.var psb.2.2.2.1, ()))) fun _ => .jump Jr20.1 ())
              (.jump Jr20.1 ()))
           (.group (sig := [[]]) (fun _Jr1 => .cons (fun _ =>
              cg_post_restore_expr hp cv pRepr pTmk pVals psb.1) .nil)
            fun Jr1 =>
            .jnz (.var psb.1)
              (.let_ ⟨.add i64, (.var hp, (.imm 760, ()))⟩ fun aoom =>
               .load i64 (.var aoom.1) fun oom =>
               .let_ ⟨.cmp .eq i64 .bool rfl, (.var oom, (.imm 0, ()))⟩ fun coom =>
               .jnz (.var coom.1)
                 (.call (as := [i64, i64, i64]) (bs := []) "kissat_cong_restore_bins"
                    (.var hp, (.var psb.2.1, (.var psb.2.2.2.1, ()))) fun _ => .jump Jr1.1 ())
                 (.jump Jr1.1 ()))
              (.jump Jr1.1 ()))) .nil)
       fun Jsb => cg_save_bins_expr Jsb.1 hp null_p.1 pfr.1) .nil)
     fun Jfr => cg_find_rebuild_expr Jfr.1 cv pRepr pVals)

public theorem cg_tail_v2_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec)
    (hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hFlush : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hd : FullHdr} {vs0 vsd : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {md : Mem 64}
    {hp tick_lim : BitVec 64} {early20 : Bool}
    (hstd : CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd)
    (hlmd : CongLitMarksClear hd.max_vars.toNat vsd.lit_mark)
    (huns : early20 = true → F0.Unsat)
    (hmd : (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_tail_v2_expr hp tick_lim h0.cur_vars h0.repr h0.tarjan_mark h0.values
      early20) md := by
  unfold cg_tail_v2_expr
  by_cases he : early20 = true
  · subst he
    sym =>
      fstep
      ftactic =>
        refine cg_clr_tmk_wp Γ hstd hlmd hmd fun h1 vs1 m1 _ hst1 hlm1 hm1 => ?_
        sym => fsteps_nogrp; ftactic =>
          exact hQ 20#64 h1 vs1 m1 hst1 hlm1 (Or.inr rfl) (fun _ => huns rfl) hm1
  · have hef : early20 = false := Bool.eq_false_iff.mpr he; subst hef
    sym =>
      fstep
      ftactic =>
        refine wp_join_group (ts := [.bool, i64])
          (fun (_do_br, _v, ()) m1 => ∃ vs1, CongCoreState F0 F_cur congAllArrs h0 hd vs0 vs1 ∧
            CongLitMarksClear hd.max_vars.toNat vs1.lit_mark ∧
            (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vs1 ⋆ R) m1)
          (fun _ (do_br, _v, ()) m1 ⟨vs1, hst1, hlm1, hm1⟩ => by
            sym =>
              fstep
              ftactic =>
                refine wp_join_group (ts := [.bool, i64, i64, i64])
                  (fun (do_br', bp, bcap, nb, ()) m2 => ∃ h2 vs2,
                    CongCoreState F0 F_cur congAllArrs h0 h2 vs0 vs2 ∧
                    CongLitMarksClear h2.max_vars.toNat vs2.lit_mark ∧
                    CgBinBufState F_cur do_br' bp bcap nb h2 vs2 ∧
                    (Eq (h2.At hp) ⋆ ArrSet h2 congAllArrs vs2 ⋆ R) m2)
                  (fun _ (do_br', bp, bcap, nb, ()) m2 ⟨h2, vs2, hst2, hlm2, hbs2, hm2⟩ => by
                    have hm_fw : (Eq (h2.At hp) ⋆ ArrSet h2 congFwdSubsumeArrs vs2 ⋆
                        (ArrSet h2 (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vs2 ⋆ R)) m2 := by
                      rw [cg_carve_fwdSubsume] at hm2; framecalc
                    c0_hcall hFwd
                    refine ⟨F0, F_cur, h2, vs2,
                      ArrSet h2 (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vs2 ⋆ R,
                      (fun _ ha => hst2.arr_lens _ (congFwdSubsumeArrs_sub_all ha)),
                      hst2.core, hlm2, hst2.repr_inv, hm_fw,
                      fun rf h3 vs3 m3 hcfg3 hlen3 hcore3 hlm3 hcv3 hfl3 hal3 htmp3 hmc3 hext3
                        hdel3 hd3 hrefs3 har_tail3 hrepr3 hrf3 huns3 hm3 => ?_⟩
                    let vs_m := cgOverlay congFwdSubsumeArrs vs3 vs2
                    have hst3 := cg_coreState_of_sub_cong hst2
                      ⟨hcfg3, hcv3, hfl3, hal3, htmp3, hmc3, hext3, hdel3, hd3⟩
                      hlen3 hcore3 hrefs3 hrepr3 (fun h => absurd h (by decide))
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide)
                    have hlm3' : CongLitMarksClear h3.max_vars.toNat vs_m.lit_mark := by
                      change CongLitMarksClear h3.max_vars.toNat (vs_m.get .lit_mark)
                      rw [cgOverlay_mem (sub := congFwdSubsumeArrs) (a := .lit_mark) (by decide)]
                      exact hlm3
                    have hm3_all : (Eq (h3.At hp) ⋆ ArrSet h3 congAllArrs vs_m ⋆ R) m3 := by
                      rw [cgOverlay_arrSet congFwdSubsumeArrs_sub_all congAllArrs_nodup (by decide)]
                      have hre : ArrSet h3 (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vs2 =
                          ArrSet h2 (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vs2 :=
                        (ArrSet.congr_hdr hcfg3).symm
                      rw [hre]; framecalc
                    have har_m : vs_m.arena = vs3.arena :=
                      cgOverlay_mem (sub := congFwdSubsumeArrs) (a := .arena) (by decide)
                    have hred_m : vs_m.red_refs = vs2.red_refs :=
                      cgOverlay_not_mem (sub := congFwdSubsumeArrs) (a := .red_refs) (by decide)
                    have hws1_m : vs_m.work_stk1 = vs2.work_stk1 :=
                      cgOverlay_not_mem (sub := congFwdSubsumeArrs) (a := .work_stk1) (by decide)
                    have har_len3 : vs_m.arena.length = vs2.arena.length := by
                      change (vs_m.get .arena).length = (vs2.get .arena).length
                      rw [hst3.arr_lens .arena (by decide), hst2.arr_lens .arena (by decide)]
                      exact congrArg BitVec.toNat (congrArg FullHdrCfg.arena_cap hcfg3)
                    clear hm3 hm_fw hm2
                    have hbs3 := cg_binBufState_after_fwd hbs2 hcfg3 hcv3 hal3 har_len3
                      (fun idx hi => by rw [har_m]; exact har_tail3 idx hi) hred_m hws1_m
                    by_cases hrf20 : rf = 20#64
                    · subst hrf20
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [])
                            (fun () m4 => ∃ h4 vs4,
                              CongCoreState F0 F_cur congAllArrs h0 h4 vs0 vs4 ∧
                              CongLitMarksClear h4.max_vars.toNat vs4.lit_mark ∧
                              (Eq (h4.At hp) ⋆ ArrSet h4 congAllArrs vs4 ⋆ R) m4)
                            (fun _ () m4 ⟨h4, vs4, hst4, hlm4, hm4⟩ => by
                              refine cg_clr_tmk_wp Γ hst4 hlm4 hm4
                                fun h5 vs5 m5 _ hst5 hlm5 hm5 => ?_
                              sym => fsteps_nogrp; ftactic =>
                                exact hQ 20#64 h5 vs5 m5 hst5 hlm5 (Or.inr rfl) (fun _ => huns3 rfl)
                                  hm5)
                            fun Jr20 hJr20 => by
                              by_cases hdb : do_br' = true
                              · subst hdb
                                sym =>
                                  fstep
                                  ftactic =>
                                    exact cg_restore_bins_call_wp Γ hRestore hst3 hlm3' hbs3
                                      hm3_all fun h4 vs4 m4 hst4 hlm4 hm4 =>
                                        hJr20 () m4 ⟨h4, vs4, hst4, hlm4, hm4⟩
                              · have hdbf : do_br' = false := Bool.eq_false_iff.mpr hdb; subst hdbf
                                sym => fsteps_nogrp; ftactic =>
                                  exact ⟨h3, vs_m, hst3, hlm3', hm3_all⟩
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [])
                            (fun () m4 => ∃ h4 vs4,
                              CongCoreState F0 F_cur congAllArrs h0 h4 vs0 vs4 ∧
                              CongLitMarksClear h4.max_vars.toNat vs4.lit_mark ∧
                              (Eq (h4.At hp) ⋆ ArrSet h4 congAllArrs vs4 ⋆ R) m4)
                            (fun _ () m4 ⟨h4, vs4, hst4, hlm4, hm4⟩ =>
                              cg_post_restore_wp Γ hFlush hst4 hlm4 hm4 hQ)
                            fun Jr1 hJr1 => by
                              by_cases hdb : do_br' = true
                              · subst hdb
                                by_cases hoom : h3.oom = 0#64
                                · sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact cg_restore_bins_call_wp Γ hRestore hst3 hlm3' hbs3
                                        hm3_all fun h4 vs4 m4 hst4 hlm4 hm4 =>
                                          hJr1 () m4 ⟨h4, vs4, hst4, hlm4, hm4⟩
                                · sym => fsteps_nogrp; ftactic =>
                                    exact ⟨h3, vs_m, hst3, hlm3', hm3_all⟩
                              · have hdbf : do_br' = false := Bool.eq_false_iff.mpr hdb; subst hdbf
                                sym => fsteps_nogrp; ftactic =>
                                  exact ⟨h3, vs_m, hst3, hlm3', hm3_all⟩)
                  fun Jsb hJsb => cg_save_bins_wp Γ hSave hst1 hlm1 hm1
                    fun do_br' bp bcap nb h2 vs2 m2 hst2 hlm2 hbs2 hm2 =>
                      hJsb (do_br', bp, bcap, nb, ()) m2 ⟨h2, vs2, hst2, hlm2, hbs2, hm2⟩)
          fun Jfr hJfr => cg_find_rebuild_wp Γ hFind hstd hlmd hmd
            fun do_br v_end vs1 m1 hst1 hlm1 hm1 =>
              hJfr (do_br, v_end, ()) m1 ⟨vs1, hst1, hlm1, hm1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
