/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.InstHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.FinishHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Limits.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Call Wrappers & State-Transition Helpers for `kissat_vivify_instantiate`
(`Proofs.Vivify.InstCalls`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Memory Views, BitVec & Relation Helpers -/

private theorem inst_unreason_sub_full : vivUnreasonArrs ⊆ vivFullArrs := by decide
private theorem inst_addBin_sub_full : addBinArrs ⊆ vivFullArrs := by decide

/-- Footprint rest outside `tmp_lits`, `values`, `level`, `reason`. -/
public abbrev instRest4 : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits, .values, .level, .reason])

private theorem inst_sub4 (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.tmp_lits, .values, .level, .reason] vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]

public theorem inst_view4 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest4 vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.tmp_lits, .values, .level, .reason] (by decide)
    vivFullArrs_nodup (by decide), inst_sub4] at hm
  exact sep_cast hm (by ac_rfl)

public theorem inst_fold4 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest4 vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.tmp_lits, .values, .level, .reason] (by decide)
    vivFullArrs_nodup (by decide), inst_sub4]
  exact sep_cast hm (by ac_rfl)

public abbrev instRest3 : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.arena, .values, .level])

private theorem inst_sub3 (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.arena, .values, .level] vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]

public theorem inst_view3 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest3 vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena, .values, .level] (by decide)
    vivFullArrs_nodup (by decide), inst_sub3] at hm
  exact sep_cast hm (by ac_rfl)

public theorem inst_fold3 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest3 vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs { vs with arena := ar } ⋆ R) m := by
  have hrem : ArrSet h instRest3 vs = ArrSet h instRest3 (vs.set .arena ar) :=
    (ArrSet.congr_vals fun _ ha =>
      ArrVals.get_set_of_not_mem (a := .arena) (by decide)
        (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  change (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
    ArrSet h vivFullArrs (vs.set .arena ar) ⋆ R) m
  rw [hrem] at hm
  rw [ArrSet.carve [ArrayFieldTag.arena, .values, .level] (by decide)
    vivFullArrs_nodup (by decide), inst_sub3]
  exact sep_cast hm (by ac_rfl)

public abbrev instRestAr : List ArrayFieldTag :=
  vivFullArrs.filter (· ≠ ArrayFieldTag.arena)

public theorem inst_view_ar {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRestAr vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena] (by decide) vivFullArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  exact sep_cast hm (by ac_rfl)

public theorem inst_fold_ar {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRestAr vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs { vs with arena := ar } ⋆ R) m := by
  have hrem : ArrSet h instRestAr vs = ArrSet h instRestAr (vs.set .arena ar) :=
    (ArrSet.congr_vals fun a ha =>
      ArrVals.get_set_ne vs (show a ≠ .arena from of_decide_eq_true (List.mem_filter.mp ha).2)
        ar).symm
  change (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
    ArrSet h vivFullArrs (vs.set .arena ar) ⋆ R) m
  rw [hrem] at hm
  rw [ArrSet.carve [ArrayFieldTag.arena] (by decide) vivFullArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  exact sep_cast hm (by ac_rfl)

private theorem inst_nodup_len_le {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hle := ih hnd.2 (ys := ys.erase a) fun z hz =>
      (List.mem_erase_of_ne (a := z) (b := a) (fun heq => hnd.1 (heq ▸ hz))).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    rw [List.length_erase_of_mem ha] at hle
    have hy_pos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

public theorem inst_nodup_div2_len_le {xs : List (BitVec 32)} {cv : Nat}
    (hnd : ((xs.map BitVec.toNat).map (· / 2)).Nodup)
    (hlt : ∀ l ∈ xs.map BitVec.toNat, l < 2 * cv) :
    xs.length ≤ cv := by
  have hsub : ∀ v ∈ (xs.map BitVec.toNat).map (· / 2), v ∈ List.range cv := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (by have := hlt l hl; omega)
  have hle := inst_nodup_len_le hnd hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

public theorem inst_bv32_lt_2_31_bits {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32) = x ∧ ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  have h1 : x &&& 0x7FFFFFFF#32 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  refine ⟨h1, ?_, ?_⟩
  · rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
      BitVec.and_zero]
  · intro heq
    have hle : (x &&& 0x7FFFFFFF#32).toNat ≤ 0x7FFFFFFF := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    rw [heq] at hle
    exact absurd hle (by decide)

public theorem viv_rel_confl_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {a b : BitVec 64}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) :
    VivRel F0 F_cur hp h0 vs0 e0 ((h.set_confl_type a).set_confl_ref b) vs e := by
  have h1 : h.CfgEq ((h.set_confl_type a).set_confl_ref b) := by cases h; rfl
  exact r.hdr h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

public theorem viv_rel_viv_cnt {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {vc : BitVec 64}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) :
    VivRel F0 F_cur hp h0 vs0 e0 (h.set_viv_cnt vc) vs e := by
  have h1 : h.CfgEq (h.set_viv_cnt vc) := by cases h; rfl
  exact r.hdr h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

public theorem inst_rel_oom_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) :
    VivRel F0 F_cur hp h0 vs0 e0 (h.set_oom 1#64) vs e := by
  have hcfg : h.CfgEq (h.set_oom 1#64) := by cases h; rfl
  have hmv : (h.set_oom 1#64).max_vars = h.max_vars := by cases h; rfl
  exact r.trans ⟨hcfg, r.m6, vivM6Rel_refl e,
    viv_denseHdrBounds_of_same r.bounds rfl rfl rfl rfl rfl rfl rfl rfl,
    viv_capBounds_of_cfgEq hcfg r.cap, viv_arrLensOk_of_cfgEq hcfg r.lens,
    viv_core_congr r.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    viv_frameDecOk_congr r.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl, r.nodup,
    by rw [hmv]; exact r.lm, by rw [hmv]; exact r.mrk, r.dm, rfl, rfl, Nat.le_refl _,
    rfl, rfl, rfl, rfl, rfl,
    fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (fun ho => False.elim (by cases h; cases ho)) rfl rfl rfl
      (fun _ _ => ⟨rfl, rfl, rfl⟩), rfl, rfl, fun _ _ => rfl, rfl⟩

public theorem inst_denseWatchLargeOk_push_false {ha hb : FullHdr} {vsa vsb : ArrVals}
    {lit w0 cref cnt : BitVec 32}
    (hdw : DenseWatchLargeOk ha vsa)
    (_hdm_b : hb.dense_mode = 0#64) (hdm_a : ha.dense_mode = 0#64)
    (hcv : hb.cur_vars = ha.cur_vars) (hal : hb.arena_len = ha.arena_len)
    (hoom : hb.oom = 0#64 → ha.oom = 0#64) (har : vsb.arena = vsa.arena)
    (hlit : lit.toNat < 2 * ha.cur_vars.toNat)
    (hpw : PushWatchPost ha vsa.watch_vec vsa.watch_stk lit w0 cref cnt false
      hb.wlen vsb.watch_vec vsb.watch_stk vsb.wsort) :
    DenseWatchLargeOk hb vsb := by
  intro _ l hl
  rw [hcv] at hl
  have h0 := hdw hdm_a l hl
  have hp_eq : arenaWatchLargePairs vsb.watch_stk (watchOff vsb.watch_vec l)
      (watchSize vsb.watch_vec l) =
      arenaWatchLargePairs vsa.watch_stk (watchOff vsa.watch_vec l)
      (watchSize vsa.watch_vec l) := by
    by_cases hll : l = lit.toNat
    · subst hll
      have hpf := hpw.2.2.2.2.2.2.2 rfl hlit
      rw [hpf.1]; exact arenaWatchLargePairs_congr hpf.2
    · have hpo := hpw.2.2.2.2.2.1 l hl hll
      rw [hpo.1]; exact arenaWatchLargePairs_congr hpo.2
  rw [hp_eq, hal, har]
  refine ⟨h0.1, fun pr hmem => ?_⟩
  have hpr := h0.2 pr hmem
  exact ⟨by rw [hcv]; exact hpr.1, hpr.2.1, fun ho hng => hpr.2.2 (hoom ho) hng⟩

private theorem inst_frameDecOk_of_bt {h h' : FullHdr} {vs vs' : ArrVals}
    {target_lvl : BitVec 64}
    (hfd : VivFrameDecOk h vs) (hcv : h'.cur_vars = h.cur_vars)
    (hcl : h'.cur_level.toNat ≤ target_lvl.toNat) (hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat)
    (hfd_eq : vs'.frame_dec = vs.frame_dec)
    (hvals : ∀ l < 2 * h.cur_vars.toNat, vs'.values[l]?.getD 0#8 =
      if (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
      then vs.values[l]?.getD 0#8 else 0#8)
    (hlvl : ∀ v < h.cur_vars.toNat,
      (vs.level[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
      vs'.level[v]?.getD 0#32 = vs.level[v]?.getD 0#32)
    (hrsn : ∀ v < h.cur_vars.toNat,
      (vs.level[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
      vs'.reason[v]?.getD 4294967295#32 = vs.reason[v]?.getD 4294967295#32) :
    VivFrameDecOk h' vs' := by
  intro L h1 hL
  rw [hfd_eq, hcv]
  have hLh : L ≤ h.cur_level.toNat := by omega
  obtain ⟨hlt, hv, hl, hr⟩ := hfd L h1 hLh
  have hle_t : (vs.level[(vs.frame_dec[L]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      target_lvl.toNat := by rw [hl]; omega
  refine ⟨hlt, ?_, ?_, ?_⟩
  · rw [hvals _ hlt]; simp only [hle_t, ↓reduceIte]; exact hv
  · rw [hlvl _ (by omega) hle_t]; exact hl
  · rw [hrsn _ (by omega) hle_t]; exact hr

private theorem inst_backtrackOk_of_cw {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar_pre : List (BitVec 32)} {tlvl : BitVec 64}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h { vs with arena := ar_pre }) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score tlvl := by
  have hcl := hcw.cur_level_le; have hcv := hb.cur_vars_le; have hte := hb.trail_end_le
  have hv : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hpt : vs.phases_target.length = h.max_vars.toNat := hlen .phases_target (by decide)
  have hpb : vs.phases_best.length = h.max_vars.toNat := hlen .phases_best (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hlv : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrs : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htr : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htp : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have hqs : vs.q_stamp.length = h.max_vars.toNat := hlen .q_stamp (by decide)
  have hft : vs.frame_trail.length = h.max_vars.toNat + 1 := hlen .frame_trail (by decide)
  have hhp : vs.heap.length = h.max_vars.toNat := hlen .heap (by decide)
  have hps : vs.pos.length = h.max_vars.toNat := hlen .pos (by decide)
  have hsc : vs.score.length = h.max_vars.toNat := hlen .score (by decide)
  exact ⟨hcv, Nat.lt_trans hb.max_vars_lt (by decide), hte,
    fun hlt => Nat.lt_of_lt_of_le hlt (Nat.le_trans hcl (Nat.le_trans hte hcv)),
    Nat.le_trans (Nat.mul_le_mul_left 2 hcv) (Nat.le_of_eq hv.symm),
    Nat.le_trans hcv (Nat.le_of_eq hpt.symm), Nat.le_trans hcv (Nat.le_of_eq hpb.symm),
    Nat.le_trans hcv (Nat.le_of_eq hfl.symm), Nat.le_trans hcv (Nat.le_of_eq hlv.symm),
    Nat.le_trans hcv (Nat.le_of_eq hrs.symm), Nat.le_trans hcv (Nat.le_of_eq htr.symm),
    Nat.le_trans hcv (Nat.le_of_eq htp.symm), Nat.le_trans hcv (Nat.le_of_eq hqs.symm),
    Nat.le_of_eq hft.symm, Nat.le_trans hcv (Nat.le_of_eq hhp.symm),
    Nat.le_trans hcv (Nat.le_of_eq hps.symm), Nat.le_trans hcv (Nat.le_of_eq hsc.symm)⟩

private theorem inst_backtrackTrailInv_of_cw {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar_pre : List (BitVec 32)}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h { vs with arena := ar_pre }) :
    BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail := by
  have hnd : ((vs.trail.take h.trail_end.toNat).map fun l => l.toNat / 2).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
    have hlt_l : h.trail_end.toNat ≤ vs.trail.length :=
      Nat.le_trans hb.trail_end_le (Nat.le_trans hb.cur_vars_le (Nat.le_of_eq hl.symm))
    simp only [List.length_map, List.length_take, Nat.min_eq_left hlt_l] at hi hj
    simp only [List.getElem_map, List.getElem_take] at heq
    exact Nat.ne_of_lt hij (hcw.trail_vars_nodup i j hi hj (by
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hlt_l),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hlt_l)]; exact heq))
  exact ⟨hcw.trail_lits_lt, hnd, hcw.vals_domain, hcw.vals_neg_iff, hcw.trail_vals_true,
    hcw.vals_pos_on_trail, hcw.vals_lvl_le, hcw.trail_pos_inv, hcw.frame_trail_lt,
    hcw.frame_trail_mono, hcw.frame_trail_before_lt⟩

/-! ## 2. Raw Callee Wrappers (`backtrack`, `unreason`, `mark_added`, `best_watch_slice`) -/

public theorem inst_bt_raw_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {ar_pre : List (BitVec 32)}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (targ : Arg Val i64)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h { vs with arena := ar_pre }) (hfd : VivFrameDecOk h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivFullArrs vs' →
      CoreWitnessInv F0 F_cur h' { vs' with arena := ar_pre } →
      VivFrameDecOk h' vs' →
      h'.cur_level.toNat = min h.cur_level.toNat targ.val.toNat →
      h'.oom = h.oom → h'.inconsistent = h.inconsistent →
      h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible → h'.wlen = h.wlen →
      h'.dense_mode = h.dense_mode → h'.probing = h.probing → h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len → h'.extend_len = h.extend_len →
      h'.arena_garbage = h.arena_garbage → h'.num_irred = h.num_irred →
      h'.num_redundant = h.num_redundant →
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (vs.level[l / 2]?.getD 0#32).toNat = 0 →
        vs'.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs'.level[l / 2]?.getD 0#32).toNat = 0) →
      (∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs → vs'.get a = vs.get a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
      (Arg.var hp, targ, ()) k .auto) m := by
  have hspec := backtrackArrSetSpec_of_spec vivFullArrs_nodup (by decide) hBt
  have hm' : (Eq (h.At hp) ⋆ ArrSet h vivFullArrs vs ⋆ (array64 (hp - 2304#64) e ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ (hspec (hp, targ.val, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) e ⋆ R, inst_backtrackOk_of_cw hb hlen hcw, hm', ?_⟩)
  split
  · rename_i hle
    exact hk h vs m (FullHdr.CfgEq.refl h) hb hlen hcw hfd (Nat.min_eq_left hle).symm
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ hv hl => ⟨hv, hl⟩) (fun _ _ => rfl) hm
  · rename_i hgt
    have hlt : targ.val.toNat < h.cur_level.toNat := by omega
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' h' vs' hpost hm_post
    have hcfg : h.CfgEq h' := by cases h; rfl
    have hr := hpost.2.2
    have htrl_le : h.trail_end.toNat ≤ vs.trail.length := by
      have hl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
      have := hb.cur_vars_le; have := hb.trail_end_le; omega
    have hcw' : CoreWitnessInv F0 F_cur h' { vs' with arena := ar_pre } :=
      coreWitnessInv_of_backtrack (vs' := { vs' with arena := ar_pre }) hcw htrl_le hlt rfl rfl
        rfl (by cases h; rfl) (by cases h; rfl) rfl rfl rfl rfl rfl hpost
    have hb' : DenseHdrBounds h' :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := Nat.le_trans hr.2.2.2.2.2.2.2.1 hb.trail_end_le
        propagated_le := hr.2.2.2.2.2.2.2.2.1 }
    have hvs_set : vs' =
        ((((((((vs.set .values vals').set .phases_target ptgt').set .phases_best pbst').set
          .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
          .heap hp').set .pos ps' := rfl
    have hlen' : ArrLensOk h' vivFullArrs vs' := by
      rw [hvs_set]
      exact ArrLensOk.set_eq (ArrLensOk.set_eq (ArrLensOk.set_eq (ArrLensOk.set_eq
        (ArrLensOk.set_eq (ArrLensOk.set_eq (ArrLensOk.set_eq (ArrLensOk.set_eq
        (ArrLensOk.set_eq (ArrLensOk.congr_hdr hcfg hlen) hr.1) hpost.1) hpost.2.1)
        hr.2.1) hr.2.2.1) hr.2.2.2.1) hr.2.2.2.2.1) hr.2.2.2.2.2.1) hr.2.2.2.2.2.2.1
    have hti := inst_backtrackTrailInv_of_cw hb hlen hcw
    have hbt_ti := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hti
    have hvals_fn := hbt_ti.2.2.2.1
    have hlvl_fn := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrsn_fn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcl' : h'.cur_level.toNat = targ.val.toNat := by cases h; rfl
    have hfd' := inst_frameDecOk_of_bt (h' := h') (vs' := vs') hfd (by cases h; rfl)
      (by rw [hcl']; exact Nat.le_refl _) (by omega) rfl hvals_fn hlvl_fn hrsn_fn
    refine hk h' vs' m' hcfg hb' hlen' hcw' hfd'
      (by rw [hcl']; exact (Nat.min_eq_right (by omega)).symm)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) ?_ ?_ (sep_cast hm_post (by ac_rfl))
    · intro l hl hvl hlvl0
      have h0le : (vs.level[l / 2]?.getD 0#32).toNat ≤ targ.val.toNat := by omega
      refine ⟨?_, ?_⟩
      · rw [hvals_fn l hl]; simp only [h0le, ↓reduceIte]; exact hvl
      · rw [hlvl_fn (l / 2) (by omega) h0le]; exact hlvl0
    · intro _ hn
      rw [hvs_set]
      exact (ArrVals.get_set_of_not_mem (a := .pos) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .heap) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .trail_pos) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .trail) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .reason) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .level) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .phases_best) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .phases_target) (by decide) hn).trans <|
          ArrVals.get_set_of_not_mem (a := .values) (by decide) hn

public theorem inst_bt_rel_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {e0 e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (targ : Arg Val i64)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h' vs' e →
      h'.cur_level.toNat = min h.cur_level.toNat targ.val.toNat → h'.oom = h.oom →
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (vs.level[l / 2]?.getD 0#32).toNat = 0 →
        vs'.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs'.level[l / 2]?.getD 0#32).toNat = 0) →
      (∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs → vs'.get a = vs.get a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
      (Arg.var hp, targ, ()) k .auto) m := by
  refine inst_bt_raw_call_wp hBt targ r.bounds r.lens r.core r.fdec hm k
    fun h' vs' m' hcfg hb' hlen' hcw' hfd' hcl hoom _ hcv hal hfr hwl hdm hprob hfl htl hmcl
      hext _ _ _ hlvl0 hun hm' => ?_
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have har : vs'.arena = vs.arena := hun .arena (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := hun .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hun .watch_stk (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hmrk : vs'.mark = vs.mark := hun .mark (by decide)
  have hrr : vs'.red_refs = vs.red_refs := hun .red_refs (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hun .glue_used (by decide)
  have hvs' : { vs' with arena := vs.arena } = vs' := by rw [← har]
  have r1 : VivRel F0 F_cur hp h vs e h' vs' e :=
    ⟨hcfg, r.m6, vivM6Rel_refl e, hb', viv_capBounds_of_cfgEq hcfg r.cap, hlen', hvs' ▸ hcw',
      hfd', by rw [hal, har]; exact r.nodup, by rw [hmv, hlm]; exact r.lm,
      by rw [hmv, hmrk]; exact r.mrk, hdm.trans r.dm, hcv, hprob, by rw [hfl]; exact Nat.le_refl _,
      hal, hfr, htl, hmcl, hext,
      fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw hdm hcv hal (fun ho => hoom.symm.trans ho)
        hwv hws (by rw [hal, har]) (fun _ _ => by rw [har]; exact ⟨rfl, rfl, rfl⟩),
      by rw [hal, har], hrr,
      fun a ha => hun a fun hs => ha (inst_unreason_sub_full hs), by rw [hgu]⟩
  exact hk h' vs' m' (r.trans r1) hcl hoom hlvl0 hun hm'

public theorem inst_unreason_raw_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    {hp : BitVec 64} {cref : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {ar_pre : List (BitVec 32)} {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h { vs with arena := ar_pre }) (hfd : VivFrameDecOk h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivFullArrs vs' →
      CoreWitnessInv F0 F_cur h' { vs' with arena := ar_pre } →
      VivFrameDecOk h' vs' →
      NonActiveReason h' vs' cref.toNat →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      h'.dense_mode = h.dense_mode → h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len → h'.first_reducible = h.first_reducible →
      h'.wlen = h.wlen → h'.probing = h.probing →
      h'.fuel = h.fuel → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.oom = h.oom → h'.inconsistent = h.inconsistent →
      (∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs → vs'.get a = vs.get a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_unreason" [i64, i32] []
      (Arg.var hp, Arg.var cref, ()) k .auto) m := by
  have hsub : vivUnreasonArrs ⊆ vivFullArrs := by decide
  have hlen_u := viv_arrLensOk_subset hsub hlen
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hti := inst_backtrackTrailInv_of_cw hb hlen hcw
  have hl0r : Level0RsnNone h vs := fun i hi hl =>
    hcw.vals_level0_rsn_none _ (hcw.trail_lits_lt i hi) (hcw.trail_vals_true i hi) hl
  refine wp_call_of_spec _ _ (hUnreason (hp, cref, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) e ⋆ ArrSet h (vivFullArrs.filter (· ∉ vivUnreasonArrs)) vs ⋆ R,
      hb.max_vars_lt, hb.cur_vars_le, hb.trail_end_le, hcw.cur_level_le, hlen_u, hti, hl0r,
      viv_carve_x hsub vivFullArrs_nodup vivUnreasonArrs_nodup hm, ?_⟩)
  intro h' vs' m' hmp hlen' hna hcl_le _ hft_eq hun hbt hm'
  have hcfg := hmp.cfg
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac' : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc' : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hlen_m := viv_arrLensOk_merge hcfg hlen hlen' hun
  have hcw' : CoreWitnessInv F0 F_cur h' { vs' with arena := ar_pre } := by
    rcases hbt with ⟨hh', hvs'⟩ | ⟨hcl0, hgt, hbp, hvs'⟩
    · rw [hh', hvs']; exact hcw
    · have htrl_le : h.trail_end.toNat ≤ vs.trail.length := by
        have hl : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
        have := hb.cur_vars_le; have := hb.trail_end_le; omega
      have hdm := hmp.dense_mode
      have hinc := hmp.inconsistent
      exact coreWitnessInv_of_backtrack hcw htrl_le
        (show (0#64 : BitVec 64).toNat < h.cur_level.toNat from hgt) hmp.cur_vars hmp.arena_len
        hmp.wlen hdm hinc hcl0 rfl (hun .watch_vec (by decide)) (hun .watch_stk (by decide)) hft_eq
        hbp
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv']; exact hb.max_vars_lt
      arena_cap_lt := by rw [hac']; exact hb.arena_cap_lt
      wcap_lt := by rw [hwc']; exact hb.wcap_lt
      cur_vars_le := by rw [hmp.cur_vars, hmv']; exact hb.cur_vars_le
      arena_len_le := by rw [hmp.arena_len, hac']; exact hb.arena_len_le
      wlen_le := by rw [hmp.wlen, hwc']; exact hb.wlen_le
      trail_end_le := by
        rw [hmp.cur_vars]
        rcases hbt with ⟨hh', _⟩ | ⟨_, _, hbp, _⟩
        · rw [hh']; exact hb.trail_end_le
        · exact Nat.le_trans hbp.2.2.2.2.2.2.2.2.2.1 hb.trail_end_le
      propagated_le := by
        rcases hbt with ⟨hh', _⟩ | ⟨_, _, hbp, _⟩
        · rw [hh']; exact hb.propagated_le
        · exact hbp.2.2.2.2.2.2.2.2.2.2.1 }
  have hfd' : VivFrameDecOk h' vs' := by
    rcases hbt with ⟨hh', hvs'⟩ | ⟨hcl0, _, _, _⟩
    · rw [hh', hvs']; exact hfd
    · exact viv_frameDecOk_of_curLevel_zero hcl0
  exact hk h' vs' m' hcfg hb' hlen_m hcw' hfd' hna hcl_le hmp.dense_mode hmp.cur_vars
    hmp.arena_len hmp.first_reducible hmp.wlen hmp.probing hmp.fuel hmp.tmp_len hmp.min_clr_len
    hmp.extend_len hmp.oom hmp.inconsistent hun
    (viv_merge_x hsub vivFullArrs_nodup vivUnreasonArrs_nodup hcfg hun hm')

public theorem inst_mark_added_raw_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {e : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (larg : Arg Val i32)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (fl' gu' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = vs.flags.length → gu'.length = 64 → gu'[23]? = vs.glue_used[23]? →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
        ArrSet h vivFullArrs { vs with flags := fl', glue_used := gu' } ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_mark_added_literal" [i64, i32] []
      (Arg.var hp, larg, ()) k .auto) m := by
  have hsub : Proofs.Limits.markAddedArrs ⊆ vivFullArrs := by decide
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  refine wp_call_of_spec _ _ <| hMarkAdded (hp, larg.val, ()) m _ X <| ArrContract.widen_bare
    (Proofs.Limits.markAddedLiteralC_widen hsub vivFullArrs_nodup frameCfgStable_emp)
    () h vs (array64 (hp - 2304#64) e ⋆ R)
    ⟨by have := hb.cur_vars_le; omega, by have := hb.cur_vars_le; omega, hgu_len⟩
    (sep_cast hm (by ac_rfl))
    (fun _ _ => hk vs.flags vs.glue_used m rfl hgu_len rfl hm) ?_
  rintro ⟨⟩ _ vs' m' ⟨_, _, rfl, hfl_eq, hgu_eq⟩ hm'
  dsimp only [Proofs.Limits.markAddedLiteralC] at hm'
  have hvs_eq : ArrVals.patch Proofs.Limits.markAddedArrs vs vs' =
      { vs with flags := vs'.flags, glue_used := vs'.glue_used } := rfl
  rw [hvs_eq] at hm'
  have hfl' : vs'.flags.length = vs.flags.length := by rw [hfl_eq]; simp
  have hgu' : vs'.glue_used.length = 64 := by
    rw [hgu_eq]
    by_cases hc0 : (vs.flags[larg.val.toNat / 2]?.getD 0#32 &&&
        if (larg.val &&& 1#32) ≠ 0#32 then 64#32 else 32#32) = 0#32
    · simp only [hc0, ↓reduceIte, extSet64List, List.length_set]; exact hgu_len
    · simp only [hc0, ↓reduceIte, hgu_len]
  have hgu23 : vs'.glue_used[23]? = vs.glue_used[23]? := by
    rw [hgu_eq]
    by_cases hc0 : (vs.flags[larg.val.toNat / 2]?.getD 0#32 &&&
        if (larg.val &&& 1#32) ≠ 0#32 then 64#32 else 32#32) = 0#32
    · simp only [hc0, ↓reduceIte, extSet64List]
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
    · simp only [hc0, ↓reduceIte]
  exact hk vs'.flags vs'.glue_used m' hfl' hgu' hgu23 (sep_cast hm' (by ac_rfl))

public theorem inst_denseWatchLargeOk_of_absent_other {h h' : FullHdr} {vs vs' : ArrVals}
    {cref : Nat}
    (hdw : DenseWatchLargeOk h vs) (hdm : h'.dense_mode = h.dense_mode)
    (hcv : h'.cur_vars = h.cur_vars) (_hal : h'.arena_len = h.arena_len)
    (hoom : h'.oom = 0#64 → h.oom = 0#64) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (habs : ∀ l < 2 * h.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs vs.watch_stk
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l), pr.2.toNat ≠ cref)
    (hother : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      (vs'.arena[r + 3]?.getD 0#32).toNat = (vs.arena[r + 3]?.getD 0#32).toNat ∧
      (vs'.arena[r + 4]?.getD 0#32).toNat = (vs.arena[r + 4]?.getD 0#32).toNat) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  rw [hcv] at hl
  have h0 := hdw (hdm.symm.trans hdm') l hl
  rw [hwv, hws]
  refine ⟨h0.1, fun pr hmem => ?_⟩
  have hpr := h0.2 pr hmem
  have hne : pr.2.toNat ≠ cref := habs l hl pr hmem
  refine ⟨by rw [hcv]; exact hpr.1, by rw [hrefs]; exact hpr.2.1, fun ho' hng' => ?_⟩
  have hm0 : pr.2.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := hpr.2.1
  obtain ⟨hg, hl3, hl4⟩ := hother pr.2.toNat hm0 hne
  have hng0 : arenaClauseGarb vs.arena pr.2.toNat = false := hg.symm.trans hng'
  have hlit := hpr.2.2 (hoom ho') hng0
  rw [hl3, hl4]
  exact hlit

private theorem inst_lits_ptr_eq (ar_ptr : BitVec 64) (cref : BitVec 32)
    (_hbd : cref.toNat + 3 < 2 * dimacsBound) :
    (ar_ptr + BitVec.setWidth 64 cref * 4#64) + 3#64 * 4#64 =
      ar_ptr + BitVec.ofNat 64 (Ty.bytes i32 * (cref.toNat + 3)) := by
  unfold dimacsBound at _hbd
  have hb4 : Ty.bytes i32 = 4 := by decide
  have hcast : BitVec.ofNat 64 (Ty.bytes i32 * (cref.toNat + 3)) =
      (BitVec.setWidth 64 cref + 3#64) * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    have hc : cref.toNat < 2 ^ 64 := Nat.lt_trans cref.isLt (by decide)
    rw [hb4, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth,
      show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl]
    omega
  rw [hcast, BitVec.add_mul, BitVec.add_assoc]

public theorem inst_bws_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} (hBws : Γ.Has "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec)
    {hp : BitVec 64} {cref new_sz : BitVec 32} (start : BitVec 32)
    {h : FullHdr} {vs : ArrVals} {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (_hgarb : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena cref.toNat = new_sz.toNat)
    (hstart : start.toNat < new_sz.toNat) (hsz_mv : new_sz.toNat ≤ h.max_vars.toNat)
    (hlits_lt : ∀ k < new_sz.toNat,
      (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
      ar'.length = vs.arena.length →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
      (arenaClauseLits ar' cref.toNat).Perm (arenaClauseLits vs.arena cref.toNat) →
      (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i → ar'[i]? = vs.arena[i]?) →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
        ArrSet h vivFullArrs { vs with arena := ar' } ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_best_watch_slice" [i64, i64, i32, i32] []
      (Arg.var hp,
       Arg.var ((h.arena + BitVec.setWidth 64 cref * 4#64) + 3#64 * 4#64),
       Arg.var start, Arg.var new_sz, ()) k .auto) m := by
  have hwf := ha.refs_wf cref.toNat href
  have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
    have hl : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    have := hb.arena_len_le; omega
  have hbd_c : cref.toNat + 3 + new_sz.toNat ≤ vs.arena.length := by
    have := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1; omega
  have hbd_max : cref.toNat + 3 < 2 * dimacsBound := by
    have := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    have := hb.arena_len_le; have := hb.arena_cap_lt; unfold dimacsBound at *; omega
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hsub : vivBestWatchSliceArrs ⊆ vivFullArrs := by decide
  have hm_c := viv_carve_x hsub vivFullArrs_nodup (by decide) hm
  have hnotin : ArrayFieldTag.arena ∉ vivBestWatchSliceArrs := by decide
  have hrest_sub : [ArrayFieldTag.arena] ⊆ vivFullArrs.filter (· ∉ vivBestWatchSliceArrs) := by
    intro a ha; simp at ha; subst ha
    simp only [List.mem_filter, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨by decide, hnotin⟩
  have hnd_rest : (vivFullArrs.filter (· ∉ vivBestWatchSliceArrs)).Nodup :=
    vivFullArrs_nodup.filter _
  rw [ArrSet.carve [ArrayFieldTag.arena] hrest_sub hnd_rest (by decide)] at hm_c
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm_c
  rw [array_slice_focus (t := i32) h.arena vs.arena (off := cref.toNat + 3) (len := new_sz.toNat)
    hbd_c] at hm_c
  let slice0 := (vs.arena.drop (cref.toNat + 3)).take new_sz.toNat
  have hsl0_len : slice0.length = new_sz.toNat := by
    simp only [slice0, List.length_take, List.length_drop]; omega
  rw [← inst_lits_ptr_eq h.arena cref hbd_max] at hm_c
  refine wp_call_of_spec _ _ (hBws
    (hp, (h.arena + BitVec.setWidth 64 cref * 4#64) + 3#64 * 4#64, start, new_sz, ()) m _ X ?_)
  refine ⟨h, vs, slice0, _, hb.max_vars_lt, hb.cur_vars_le, hstart, by omega,
    by rw [hsl0_len]; unfold dimacsBound at *; omega, viv_arrLensOk_subset hsub hlen,
    fun j _ hj => ?_, by framecalc using hm_c, ?_⟩
  · have hj' : j < slice0.length := by rw [hsl0_len]; exact hj
    simp only [slice0, List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_take,
      List.getElem_drop]
    have hgt := hlits_lt j hj
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hgt
  intro slice' m' hlen_sl hperm _ _ hm'
  have hsl'_len : slice'.length = new_sz.toNat := hlen_sl.trans hsl0_len
  let ar' := vs.arena.take (cref.toNat + 3) ++ slice' ++
    vs.arena.drop (cref.toNat + 3 + new_sz.toNat)
  have har'_len : ar'.length = vs.arena.length := by
    simp only [ar', List.length_append, List.length_take, List.length_drop, hsl'_len]; omega
  have hout : ∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i →
      ar'[i]? = vs.arena[i]? := by
    intro i hi
    have hb_take : (vs.arena.take (cref.toNat + 3)).length = cref.toNat + 3 :=
      List.length_take_of_le (by omega)
    rcases hi with hlt | hge
    · have h1 : i < (vs.arena.take (cref.toNat + 3) ++ slice').length := by
        rw [List.length_append, hb_take]; omega
      dsimp only [ar']
      rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt hlt]
    · by_cases hi_len : i < vs.arena.length
      · have h1 : (vs.arena.take (cref.toNat + 3) ++ slice').length ≤ i := by
          rw [List.length_append, hb_take, hsl'_len]; exact hge
        dsimp only [ar']
        rw [List.getElem?_append_right h1, List.length_append, hb_take, hsl'_len,
          List.getElem?_drop]
        congr 1; omega
      · rw [List.getElem?_eq_none (by rw [har'_len]; omega), List.getElem?_eq_none (by omega)]
  have hperm_sl : slice'.Perm slice0 := by
    have ht1 : slice'.take new_sz.toNat = slice' := List.take_of_length_le (by omega)
    have ht2 : slice0.take new_sz.toNat = slice0 := List.take_of_length_le (by omega)
    rwa [ht1, ht2] at hperm
  have hperm_lits :
      (arenaClauseLits ar' cref.toNat).Perm (arenaClauseLits vs.arena cref.toNat) := by
    have hsz' : arenaClauseSize ar' cref.toNat = new_sz.toNat := by
      unfold arenaClauseSize; rw [hout (cref.toNat + 2) (Or.inl (by omega))]; exact hsz_eq
    have h_ar' : arenaClauseLits ar' cref.toNat = slice'.map BitVec.toNat := by
      unfold arenaClauseLits; rw [hsz']
      have htk : (ar'.drop (cref.toNat + 3)).take new_sz.toNat = slice' := by
        refine List.ext_getElem? fun j => ?_
        by_cases hj : j < new_sz.toNat
        · have hb_tk : (vs.arena.take (cref.toNat + 3)).length = cref.toNat + 3 :=
            List.length_take_of_le (by omega)
          have h1 : cref.toNat + 3 + j < (vs.arena.take (cref.toNat + 3) ++ slice').length := by
            rw [List.length_append, hb_tk, hsl'_len]; omega
          have h2 : (vs.arena.take (cref.toNat + 3)).length ≤ cref.toNat + 3 + j := by
            rw [hb_tk]; omega
          rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
          dsimp only [ar']
          rw [List.getElem?_append_left h1, List.getElem?_append_right h2, hb_tk,
            show cref.toNat + 3 + j - (cref.toNat + 3) = j by omega,
            List.getElem?_eq_getElem (by rw [hsl'_len]; exact hj)]
        · rw [List.getElem?_eq_none (by simp only [List.length_take, List.length_drop]; omega),
            List.getElem?_eq_none (by rw [hsl'_len]; omega)]
      rw [htk]
    have h_ar : arenaClauseLits vs.arena cref.toNat = slice0.map BitVec.toNat := by
      unfold arenaClauseLits; rw [hsz_eq]
    rw [h_ar', h_ar]
    exact hperm_sl.map BitVec.toNat
  have hmb := modifyClauseBody_preserves_arena hal_len har'_len ha href
    (fun i hi => by
      rw [hsz_eq] at hi
      exact hout i (by rcases hi with h1 | h2; exact Or.inl (by omega); exact Or.inr h2))
    (hout (cref.toNat + 2) (Or.inl (by omega))) hperm_lits
  have hnd' := arenaPermEq_pres_nodup hmb.2 hnd
  have hrefs' :
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat := hmb.2.1
  have hrpl := array_slice_replace (t := i32) h.arena vs.arena slice'
    (off := cref.toNat + 3) (len := new_sz.toNat) hbd_c hsl'_len
  change array (t := i32) h.arena ar' = _ at hrpl
  rw [← inst_lits_ptr_eq h.arena cref hbd_max] at hrpl
  have hm_m1 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
      (array (t := i32) h.arena ar' ⋆ ArrSet h
        ((vivFullArrs.filter (· ∉ vivBestWatchSliceArrs)).filter (· ∉ [ArrayFieldTag.arena]))
        vs ⋆ R)) m' := by
    rw [hrpl]; framecalc using hm'
  have hun_ar : ∀ a, a ∉ [ArrayFieldTag.arena] →
      (vs.set .arena ar').get a = vs.get a := fun _ hn =>
    ArrVals.get_set_of_not_mem (a := .arena) (by decide) hn
  have hm_m2 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
      (ArrSet h (vivFullArrs.filter (· ∉ vivBestWatchSliceArrs))
        (vs.set .arena ar') ⋆ R)) m' := by
    rw [viv_arrSet_congr_unowned (as := vivFullArrs.filter (· ∉ vivBestWatchSliceArrs))
        (sub := [ArrayFieldTag.arena]) (FullHdr.CfgEq.refl h) (fun a ha => hun_ar a ha)] at hm_m1
    rw [ArrSet.carve [ArrayFieldTag.arena] hrest_sub hnd_rest (by decide)]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
    exact sep_cast hm_m1 (by ac_rfl)
  have hm_m3 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs { vs with arena := ar' } ⋆ R) m' := by
    change (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs (vs.set .arena ar') ⋆ R) m'
    rw [show ArrSet h vivBestWatchSliceArrs vs =
        ArrSet h vivBestWatchSliceArrs (vs.set .arena ar') from
      (ArrSet.congr_vals fun a ha =>
        ArrVals.get_set_ne vs (show a ≠ .arena from fun heq => hnotin (heq ▸ ha)) ar').symm]
      at hm_m2
    rw [ArrSet.carve vivBestWatchSliceArrs hsub vivFullArrs_nodup (by decide)]
    exact sep_cast hm_m2 (by ac_rfl)
  exact hk ar' m' har'_len hmb.1 hnd' hrefs' hperm_lits hout hm_m3

/-! ## 3. Branch A & Branch B State-Transition Helpers -/

public theorem instKeptBv_mono_len (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (lit : BitVec 32) (cref : Nat) {i j : Nat} (hij : i ≤ j) :
    (instKeptBv ar vals lvl lit cref i).length ≤ (instKeptBv ar vals lvl lit cref j).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, instKeptBv_succ]; dsimp only
    split <;> (try simp only [List.length_append, List.length_cons, List.length_nil]) <;> omega

public theorem inst_bin_step_inv {kept : List (BitVec 32)} {b0 b1 cl : BitVec 32}
    (hx_ne : ∀ z ∈ kept, z ≠ 0xFFFFFFFF#32)
    (h1 : kept = [] → b0 = 0xFFFFFFFF#32 ∧ b1 = 0xFFFFFFFF#32)
    (h2 : ∀ x, kept = [x] → b0 = x ∧ b1 = 0xFFFFFFFF#32)
    (h3 : ∀ x y, kept = [x, y] → b0 = x ∧ b1 = y)
    (hle : (kept ++ [cl]).length ≤ 2) :
    let b0' := if b0 = 0xFFFFFFFF#32 then cl else b0
    let b1' := if b0 = 0xFFFFFFFF#32 then b1 else cl
    (kept ++ [cl] = [] → b0' = 0xFFFFFFFF#32 ∧ b1' = 0xFFFFFFFF#32) ∧
    (∀ x, kept ++ [cl] = [x] → b0' = x ∧ b1' = 0xFFFFFFFF#32) ∧
    (∀ x y, kept ++ [cl] = [x, y] → b0' = x ∧ b1' = y) := by
  cases kept with
  | nil =>
    obtain ⟨hb0, hb1⟩ := h1 rfl; dsimp only
    simp only [hb0, hb1, ↓reduceIte, List.nil_append]
    exact ⟨by simp, fun x hx => (by cases hx; exact ⟨rfl, trivial⟩), fun _ _ h => (by cases h)⟩
  | cons x xs =>
    cases xs with
    | nil =>
      obtain ⟨hb0, hb1⟩ := h2 x rfl
      have hne := hx_ne x List.mem_cons_self; dsimp only
      simp only [hb0, hne, ↓reduceIte, List.cons_append, List.nil_append]
      exact ⟨by simp, fun _ h => (by cases h), fun a b hab => (by cases hab; exact ⟨rfl, rfl⟩)⟩
    | cons y ys => simp only [List.cons_append, List.length_append, List.length_cons] at hle; omega

public theorem inst_bin_pair_eq {kept : List (BitVec 32)} {b0 b1 : BitVec 32}
    (hlen2 : kept.length = 2) (h3 : ∀ x y, kept = [x, y] → b0 = x ∧ b1 = y) :
    kept = [b0, b1] := by
  rcases kept with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen2
  obtain ⟨rfl, rfl⟩ := h3 x y rfl; rfl

public theorem inst_bin_bt0_cw {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h3c h4 : FullHdr} {vs0 vs3 vs4 : ArrVals} {e0 e3 : List (BitVec 64)}
    {cref : BitVec 32} {fl' : List (BitVec 32)} {ag' ni' nr' : BitVec 64}
    (r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3)
    (_hdw0 : DenseWatchLargeOk h0 vs0) (hdm3 : h3c.dense_mode = 0#64)
    (hoom3 : h3c.oom = 0#64)
    (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3c.arena_len.toNat)
    (_hfl' : fl'.length = vs3.flags.length)
    (hcfg4 : ((h3c.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr' |>.CfgEq h4)
    (hb4 : DenseHdrBounds h4) (hlen4 : ArrLensOk h4 vivFullArrs vs4)
    (hcw4_pre : CoreWitnessInv F0 F_cur h4 { vs4 with arena := vs3.arena })
    (hcl4 : h4.cur_level = 0#64) (hoom4 : h4.oom = 0#64)
    (hcv4 : h4.cur_vars = h3c.cur_vars) (hal4 : h4.arena_len = h3c.arena_len)
    (hfr4 : h4.first_reducible = h3c.first_reducible)
    (hwl4 : h4.wlen = h3c.wlen) (hdm4 : h4.dense_mode = 0#64)
    (hprob4 : h4.probing = h3c.probing) (hfl4 : h4.fuel = h3c.fuel)
    (htl4 : h4.tmp_len = h3c.tmp_len) (hmcl4 : h4.min_clr_len = h3c.min_clr_len)
    (hext4 : h4.extend_len = h3c.extend_len)
    (har4 : vs4.arena = vs3.arena.set cref.toNat (arenaHdr vs3.arena cref.toNat ||| 524288#32))
    (hun4 : ∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs →
      vs4.get a = ({ vs3 with arena := vs4.arena, flags := fl' } : ArrVals).get a) :
    VivRel F0 F_cur hp h0 vs0 e0 h4 vs4 e3 ∧ DenseHdrBounds h4 ∧ ArrLensOk h4 vivFullArrs vs4 ∧
      CoreWitnessInv F0 F_cur h4 vs4 ∧ ArenaVarsNodup h4.arena_len.toNat vs4.arena ∧
      h4.cur_level = 0#64 ∧ h4.dense_mode = 0#64 ∧ h4.oom = 0#64 ∧
      h4.cur_level.toNat ≤ h0.cur_level.toNat := by
  have hal0 : h3c.arena_len.toNat ≤ vs3.arena.length := by
    have hl : vs3.arena.length = h3c.arena_cap.toNat := r3c.lens .arena (by decide)
    have := r3c.bounds.arena_len_le; omega
  have hmg := viv_arena_compact_mark_garb hal0 r3c.core.arena r3c.nodup href3 rfl (fun _ _ => rfl)
  dsimp only at hmg
  rw [← har4] at hmg
  have hrefs_g := hmg.1
  have hsrch_g : arenaLargeSrchOk (arenaClauseRefs vs4.arena h3c.arena_len.toNat) vs4.arena := by
    have h0 := viv_simplify_nsz1_or_2_srch r3c.bounds (viv_arrLensOk_subset (by decide) r3c.lens)
      r3c.core.arena r3c.nodup r3c.core.srch_ok href3 rfl (fun _ _ => rfl)
    dsimp only at h0; rw [← har4] at h0; exact h0
  have hna4 := nonActiveReason_of_level0 hcl4
    (fun i hi => by
      have hv1 := hcw4_pre.trail_vals_true i hi
      have hlt := hcw4_pre.trail_lits_lt i hi
      have hlvl := hcw4_pre.vals_lvl_le _ hlt hv1
      simpa only [hcl4] using hlvl)
    (fun i hi hl0 => hcw4_pre.vals_level0_rsn_none _
      (hcw4_pre.trail_lits_lt i hi) (hcw4_pre.trail_vals_true i hi) hl0)
    (cref := cref.toNat)
  have hwv4 : vs4.watch_vec = vs3.watch_vec := hun4 .watch_vec (by decide)
  have hws4 : vs4.watch_stk = vs3.watch_stk := hun4 .watch_stk (by decide)
  have hmw4 : ModeWatchesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat h4.wlen.toNat
      h4.dense_mode vs4.arena vs4.watch_vec vs4.watch_stk :=
    viv_modeWatchesInv_with_refs hcw4_pre.watches hdm4 (by rw [hal4]; exact hrefs_g)
  have hcw4 := viv_cw_update_arena_watches (h' := h4) (vs' := vs4) hcw4_pre hna4 rfl rfl rfl rfl
    (fun hi => hcw4_pre.inconsistent_sound hi) rfl rfl rfl rfl rfl rfl
    (by rw [hal4]; exact hrefs_g)
    (fun r hr hrc => hmg.2.2.2 r (by rwa [hal4] at hr) hrc)
    (by rw [hcv4, hal4]; exact hmg.2.1) hmw4 (by rw [hal4]; exact hsrch_g)
  have hdw4 : DenseWatchLargeOk h3c vs3 → DenseWatchLargeOk h4 vs4 := fun hdw3 => by
    have hwf := r3c.core.arena.refs_wf cref.toNat href3
    have hlt3 : cref.toNat < vs3.arena.length := by omega
    have hgarb_cref : arenaClauseGarb vs4.arena cref.toNat = true := by
      unfold arenaClauseGarb arenaHdr
      rw [har4, List.getElem?_eq_getElem (by rw [List.length_set]; exact hlt3), Option.getD_some,
        List.getElem_set_self (by rw [List.length_set]; exact hlt3)]
      exact decide_eq_true (viv_bv32_garb_bits (arenaHdr vs3.arena cref.toNat)).1
    refine viv_denseWatchLargeOk_markGarb_gen hdw3 (hdm4.trans hdm3.symm) hcv4 hal4
      (fun _ => hoom3) (by rw [hal4]; exact hrefs_g)
      (fun l hl => by rw [hwv4, hws4]; exact List.Sublist.refl _) hgarb_cref
      fun r hr hrc => ?_
    have hg_eq := (hmg.2.2.2 r hr hrc).2
    have hwf_c := r3c.core.arena.refs_wf cref.toNat href3
    have hwf_r := r3c.core.arena.refs_wf r hr
    have hdj := Forward.arenaRefs_disjoint href3 hr (Ne.symm hrc)
    have hne3 : r + 3 ≠ cref.toNat := by rcases hdj with h1 | h2 <;> omega
    have hne4 : r + 4 ≠ cref.toNat := by rcases hdj with h1 | h2 <;> omega
    refine ⟨hg_eq, ?_, ?_⟩
    · rw [har4, List.getElem?_set_ne hne3.symm]
    · rw [har4, List.getElem?_set_ne hne4.symm]
  have hnd4 : ArenaVarsNodup h4.arena_len.toNat vs4.arena := by
    rw [hal4]; exact hmg.2.2.1
  have hcfg34 : h3c.CfgEq h4 := by
    have : h3c.CfgEq (((h3c.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr') := by
      cases h3c; rfl
    exact this.trans hcfg4
  have hmv34 : h4.max_vars = h3c.max_vars := congrArg FullHdrCfg.max_vars hcfg34
  have hlm4 : vs4.lit_mark = vs3.lit_mark := hun4 .lit_mark (by decide)
  have hmrk4 : vs4.mark = vs3.mark := hun4 .mark (by decide)
  have hrr4 : vs4.red_refs = vs3.red_refs := hun4 .red_refs (by decide)
  have hgu4 : vs4.glue_used = vs3.glue_used := hun4 .glue_used (by decide)
  have hun_full : ∀ a : ArrayFieldTag, a ∉ vivFullArrs → vs4.get a = vs3.get a := fun a ha =>
    (hun4 a fun hs => ha (inst_unreason_sub_full hs)).trans (by
      show ((vs3.set .arena vs4.arena).set .flags fl').get a = vs3.get a
      exact (ArrVals.get_set_of_not_mem (a := .flags) (by decide) ha).trans <|
        ArrVals.get_set_of_not_mem (a := .arena) (by decide) ha)
  have r34 : VivRel F0 F_cur hp h3c vs3 e3 h4 vs4 e3 :=
    ⟨hcfg34, r3c.m6, vivM6Rel_refl e3, hb4, viv_capBounds_of_cfgEq hcfg34 r3c.cap, hlen4,
      hcw4, viv_frameDecOk_of_curLevel_zero hcl4, hnd4,
      by rw [hmv34, hlm4]; exact r3c.lm, by rw [hmv34, hmrk4]; exact r3c.mrk,
      hdm4, hcv4, hprob4, by rw [hfl4]; exact Nat.le_refl _, hal4, hfr4, htl4,
      hmcl4, hext4, hdw4, by rw [hal4]; exact hrefs_g, hrr4, hun_full, by rw [hgu4]⟩
  exact ⟨r3c.trans r34, hb4, hlen4, hcw4, hnd4, hcl4, hdm4, hoom4,
    by rw [hcl4]; exact Nat.zero_le _⟩

public theorem inst_add_bin_viv_rel {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h4 h5 : FullHdr} {vs0 vs4 vs5 : ArrVals} {e0 e3 : List (BitVec 64)}
    (r4 : VivRel F0 F_cur hp h0 vs0 e0 h4 vs4 e3)
    (hcfg45 : h4.CfgEq h5) (hb5 : DenseHdrBounds h5) (hlen5 : ArrLensOk h5 vivFullArrs vs5)
    (hct5 : ClauseTrailOk F0 F_cur h5 vs5)
    (hcl5 : h5.cur_level = 0#64) (hdm5 : h5.dense_mode = 0#64)
    (hcv5 : h5.cur_vars = h4.cur_vars) (hal5 : h5.arena_len = h4.arena_len)
    (hfr5 : h5.first_reducible = h4.first_reducible)
    (hprob5 : h5.probing = h4.probing) (hfl5 : h5.fuel = h4.fuel)
    (htl5 : h5.tmp_len = h4.tmp_len) (hmcl5 : h5.min_clr_len = h4.min_clr_len)
    (hextl5 : h5.extend_len = h4.extend_len)
    (hdw5 : DenseWatchLargeOk h4 vs4 → DenseWatchLargeOk h5 vs5)
    (har5 : vs5.arena = vs4.arena)
    (hmw5 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat
      h5.dense_mode vs5.arena vs5.watch_vec vs5.watch_stk)
    (hun5 : ∀ a : ArrayFieldTag, a ∉ addBinArrs → vs5.get a = vs4.get a)
    (hgu5 : vs5.glue_used[23]? = vs4.glue_used[23]?) :
    VivRel F0 F_cur hp h0 vs0 e0 h5 vs5 e3 := by
  have hcw5 := Forward.coreWitnessInv_of_clauseTrailOk_lvl0 hct5 hcl5
    (by rw [hcv5, hal5, har5]; exact r4.core.arena) hmw5
    (by rw [har5, hal5]; exact r4.core.srch_ok)
  have hmv45 : h5.max_vars = h4.max_vars := congrArg FullHdrCfg.max_vars hcfg45
  have hlm5 : vs5.lit_mark = vs4.lit_mark := hun5 .lit_mark (by decide)
  have hmrk5 : vs5.mark = vs4.mark := hun5 .mark (by decide)
  have hrr5 : vs5.red_refs = vs4.red_refs := hun5 .red_refs (by decide)
  have r45 : VivRel F0 F_cur hp h4 vs4 e3 h5 vs5 e3 :=
    ⟨hcfg45, r4.m6, vivM6Rel_refl e3, hb5, viv_capBounds_of_cfgEq hcfg45 r4.cap, hlen5, hcw5,
      viv_frameDecOk_of_curLevel_zero hcl5, by rw [hal5, har5]; exact r4.nodup,
      by rw [hmv45, hlm5]; exact r4.lm, by rw [hmv45, hmrk5]; exact r4.mrk,
      hdm5, hcv5, hprob5, by rw [hfl5]; exact Nat.le_refl _, hal5, hfr5, htl5, hmcl5,
      hextl5, hdw5, by rw [hal5, har5], hrr5,
      fun a ha => hun5 a fun hs => ha (inst_addBin_sub_full hs), hgu5⟩
  exact r4.trans r45

private theorem inst_shrink_srch_ok {F_cur : List (List Nat)} {cv al cref old_sz new_sz : Nat}
    {ar0 ar_fin : List (BitVec 32)}
    (ha0 : ArenaClausesInv F_cur cv al ar0) (href : cref ∈ arenaClauseRefs ar0 al)
    (hsrch0 : arenaLargeSrchOk (arenaClauseRefs ar0 al) ar0)
    (hrefs : arenaClauseRefs ar_fin al = arenaClauseRefs ar0 al)
    (hsz3 : 3 ≤ new_sz) (hpos : ar_fin[cref + 1]? = some 2#32)
    (hsz' : ar_fin[cref + 2]? = some (BitVec.ofNat 32 new_sz)) (hsz_lt : new_sz < 2 ^ 32)
    (hout : ∀ i, i < cref ∨ cref + 3 + old_sz ≤ i → ar_fin[i]? = ar0[i]?)
    (hold : old_sz = arenaClauseSize ar0 cref) :
    arenaLargeSrchOk (arenaClauseRefs ar_fin al) ar_fin := by
  intro r hr hng
  rw [hrefs] at hr
  by_cases hrc : r = cref
  · subst hrc
    rw [hpos, hsz', Option.getD_some, Option.getD_some]
    simp only [show (2#32 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsz_lt]
    omega
  · have hwf_c := ha0.refs_wf cref href
    have hwf_r := ha0.refs_wf r hr
    have hdj := Forward.arenaRefs_disjoint href hr (Ne.symm hrc)
    have h0 : ar_fin[r]? = ar0[r]? := hout r (by rcases hdj with h1 | h2 <;> omega)
    have h1 : ar_fin[r + 1]? = ar0[r + 1]? := hout (r + 1) (by rcases hdj with h1 | h2 <;> omega)
    have h2 : ar_fin[r + 2]? = ar0[r + 2]? := hout (r + 2) (by rcases hdj with h1 | h2 <;> omega)
    rw [h1, h2]
    exact hsrch0 r hr (by rwa [← h0])

public theorem inst_shrink_post_unreason {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h_uw h5 : FullHdr} {vs0 vs_uw vs5 : ArrVals}
    {e0 e3 : List (BitVec 64)} {cref new_sz : BitVec 32}
    {ar_fin fl' gu' : List (BitVec 32)}
    (r_uw : VivRel F0 F_cur hp h0 vs0 e0 h_uw vs_uw e3)
    (hdw0 : DenseWatchLargeOk h0 vs0) (hdm_uw : h_uw.dense_mode = 0#64)
    (hoom_uw : h_uw.oom = 0#64)
    (href_uw : cref.toNat ∈ arenaClauseRefs vs_uw.arena h_uw.arena_len.toNat)
    (habs : ∀ l < 2 * h_uw.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs vs_uw.watch_stk
      (watchOff vs_uw.watch_vec l) (watchSize vs_uw.watch_vec l), pr.2 ≠ cref)
    (hsz3 : 3 ≤ new_sz.toNat) (hsz_lt : new_sz.toNat < arenaClauseSize vs_uw.arena cref.toNat)
    (nhdr : BitVec 32) (hhdr_eq : ar_fin[cref.toNat]? = some nhdr)
    (hbits : let mid := if arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 = 0#32
               then arenaHdr vs_uw.arena cref.toNat ||| 8388608#32
               else arenaHdr vs_uw.arena cref.toNat
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧
               nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hpos' : ar_fin[cref.toNat + 1]? = some 2#32)
    (hsz' : ar_fin[cref.toNat + 2]? = some new_sz)
    (hshrk0 : arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 = 0#32 →
      ar_fin[cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat - 1]? = some 4294967295#32 ∧
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat - 1 →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (hshrk1 : arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (har_len : ar_fin.length = vs_uw.arena.length)
    (hout : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat ≤ i →
      ar_fin[i]? = vs_uw.arena[i]?)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h_uw.cur_vars.toNat)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_fin cref.toNat)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_fin cref.toNat)))
    (hgarb_fin : arenaClauseGarb ar_fin cref.toNat = false)
    (hcfg_uw5 : h_uw.CfgEq h5) (hb5 : DenseHdrBounds h5) (hlen5 : ArrLensOk h5 vivFullArrs vs5)
    (hcw5_pre : CoreWitnessInv F0 F_cur h5 { vs5 with arena := vs_uw.arena })
    (hfd5 : VivFrameDecOk h5 vs5) (hna5 : NonActiveReason h5 vs5 cref.toNat)
    (hdm5 : h5.dense_mode = h_uw.dense_mode) (hcv5 : h5.cur_vars = h_uw.cur_vars)
    (hal5 : h5.arena_len = h_uw.arena_len) (hfr5 : h5.first_reducible = h_uw.first_reducible)
    (_hwl5 : h5.wlen = h_uw.wlen)
    (hprob5 : h5.probing = h_uw.probing) (hfl5 : h5.fuel = h_uw.fuel)
    (htl5 : h5.tmp_len = h_uw.tmp_len) (hmcl5 : h5.min_clr_len = h_uw.min_clr_len)
    (hext5 : h5.extend_len = h_uw.extend_len) (hoom5 : h5.oom = h_uw.oom)
    (hgu23_eq : gu'[23]? = vs_uw.glue_used[23]?)
    (hun5 : ∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs →
      vs5.get a =
        ({ vs_uw with arena := ar_fin, flags := fl', glue_used := gu' } : ArrVals).get a) :
    VivRel F0 F_cur hp h0 vs0 e0 h5 vs5 e3 ∧
      ArenaClausesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat vs5.arena ∧
      ArenaVarsNodup h5.arena_len.toNat vs5.arena ∧
      (∀ l < 2 * h5.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs vs5.watch_stk
        (watchOff vs5.watch_vec l) (watchSize vs5.watch_vec l), pr.2 ≠ cref) ∧
      h5.dense_mode = 0#64 ∧ h5.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs5.arena h5.arena_len.toNat ∧
      arenaClauseGarb vs5.arena cref.toNat = false := by
  have har5 : vs5.arena = ar_fin := hun5 .arena (by decide)
  have hwv5 : vs5.watch_vec = vs_uw.watch_vec := hun5 .watch_vec (by decide)
  have hws5 : vs5.watch_stk = vs_uw.watch_stk := hun5 .watch_stk (by decide)
  have hal_len : h_uw.arena_len.toNat ≤ vs_uw.arena.length := by
    have hl : vs_uw.arena.length = h_uw.arena_cap.toNat := r_uw.lens .arena (by decide)
    have := r_uw.bounds.arena_len_le; omega
  have hal_bd : h_uw.arena_len.toNat < 2 ^ 32 := by
    have := r_uw.bounds.arena_len_le; have := r_uw.bounds.arena_cap_lt
    unfold dimacsBound at *; omega
  have hsz_bv : BitVec.ofNat 32 new_sz.toNat = new_sz := BitVec.eq_of_toNat_eq (by simp)
  have hshr := viv_shrink_glue_inv hal_len hal_bd har_len r_uw.core.arena r_uw.nodup href_uw
    hsz3 hsz_lt nhdr hhdr_eq hbits (hsz_bv.symm ▸ hsz') hshrk0 hshrk1 hout hlits_lt hlits_nd
    hlits_ent
  have hsrch5 := inst_shrink_srch_ok r_uw.core.arena href_uw r_uw.core.srch_ok hshr.2.2 hsz3
    hpos' (hsz_bv.symm ▸ hsz') new_sz.isLt hout rfl
  have hmw5 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat
      h5.dense_mode vs5.arena vs5.watch_vec vs5.watch_stk := by
    rw [har5]
    exact viv_modeWatchesInv_with_refs hcw5_pre.watches (hdm5.trans hdm_uw)
      (by rw [hal5]; exact hshr.2.2)
  have hcw5 := viv_cw_update_arena_watches (h' := h5) (vs' := vs5) hcw5_pre hna5 rfl rfl rfl rfl
    (fun hi => hcw5_pre.inconsistent_sound hi) rfl rfl rfl rfl rfl rfl
    (by rw [hal5, har5]; exact hshr.2.2)
    (fun r hr hrc => by
      dsimp only at hr; rw [hal5] at hr
      have hwf_c := r_uw.core.arena.refs_wf cref.toNat href_uw
      have hwf_r := r_uw.core.arena.refs_wf r hr
      have hdj := Forward.arenaRefs_disjoint href_uw hr (Ne.symm hrc)
      have hsub_eq : ∀ j, r ≤ j → j < r + 3 + arenaClauseSize vs_uw.arena r →
          ar_fin[j]? = vs_uw.arena[j]? := fun j hj1 hj2 =>
        hout j (by rcases hdj with h1 | h2 <;> omega)
      have hsz_r : arenaClauseSize ar_fin r = arenaClauseSize vs_uw.arena r := by
        unfold arenaClauseSize; rw [hsub_eq (r + 2) (by omega) (by omega)]
      have hg_r : arenaClauseGarb ar_fin r = arenaClauseGarb vs_uw.arena r := by
        unfold arenaClauseGarb arenaHdr; rw [hsub_eq r (by omega) (by omega)]
      have hbd0 : r + 3 + arenaClauseSize vs_uw.arena r ≤ vs_uw.arena.length := by
        have := Nat.le_trans (Nat.le_trans hwf_r.2.2.1 hwf_r.2.2.2.1) hal_len; omega
      have hbd1 : r + 3 + arenaClauseSize ar_fin r ≤ ar_fin.length := by
        rw [hsz_r, har_len]; exact hbd0
      rw [har5]
      exact ⟨arenaClauseLits_eq_of_hold hbd0 hbd1 hsz_r
        (fun j hj => by
          dsimp only at hj
          exact hsub_eq (r + 3 + j) (by omega) (by omega)), hg_r⟩)
    (by rw [hcv5, hal5, har5]; exact hshr.1) hmw5 (by rw [hal5, har5]; exact hsrch5)
  have hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5 := fun hdw0 => by
    refine inst_denseWatchLargeOk_of_absent_other (r_uw.dw hdw0) hdm5 hcv5 hal5
      (fun _ => hoom_uw) hwv5 hws5 (by rw [hal5, har5]; exact hshr.2.2)
      (fun l hl pr hmem heq => habs l hl pr hmem (BitVec.eq_of_toNat_eq (by rw [heq])))
      fun r hr hrc => ?_
    have hwf_c := r_uw.core.arena.refs_wf cref.toNat href_uw
    have hwf_r := r_uw.core.arena.refs_wf r hr
    have hdj := Forward.arenaRefs_disjoint href_uw hr (Ne.symm hrc)
    rw [har5]
    refine ⟨?_, ?_, ?_⟩
    · unfold arenaClauseGarb arenaHdr
      rw [hout r (by rcases hdj with h1 | h2 <;> omega)]
    · rw [hout (r + 3) (by rcases hdj with h1 | h2 <;> omega)]
    · rw [hout (r + 4) (by rcases hdj with h1 | h2 <;> omega)]
  have hmv_uw5 : h5.max_vars = h_uw.max_vars := congrArg FullHdrCfg.max_vars hcfg_uw5
  have hlm5 : vs5.lit_mark = vs_uw.lit_mark := hun5 .lit_mark (by decide)
  have hmrk5 : vs5.mark = vs_uw.mark := hun5 .mark (by decide)
  have hrr5 : vs5.red_refs = vs_uw.red_refs := hun5 .red_refs (by decide)
  have hgu5 : vs5.glue_used = gu' := hun5 .glue_used (by decide)
  have hun_uw5 : ∀ a : ArrayFieldTag, a ∉ vivFullArrs → vs5.get a = vs_uw.get a := fun a ha =>
    (hun5 a fun hs => ha (inst_unreason_sub_full hs)).trans (by
      show (((vs_uw.set .arena ar_fin).set .flags fl').set .glue_used gu').get a = vs_uw.get a
      exact (ArrVals.get_set_of_not_mem (a := .glue_used) (by decide) ha).trans <|
        (ArrVals.get_set_of_not_mem (a := .flags) (by decide) ha).trans <|
          ArrVals.get_set_of_not_mem (a := .arena) (by decide) ha)
  have r_uw5 : VivRel F0 F_cur hp h_uw vs_uw e3 h5 vs5 e3 :=
    ⟨hcfg_uw5, r_uw.m6, vivM6Rel_refl e3, hb5, viv_capBounds_of_cfgEq hcfg_uw5 r_uw.cap,
      hlen5, hcw5, hfd5, by rw [hal5, har5]; exact hshr.2.1,
      by rw [hmv_uw5, hlm5]; exact r_uw.lm, by rw [hmv_uw5, hmrk5]; exact r_uw.mrk,
      hdm5.trans hdm_uw, hcv5, hprob5, by rw [hfl5]; exact Nat.le_refl _, hal5, hfr5, htl5,
      hmcl5, hext5, fun _ => hdw5 hdw0, by rw [hal5, har5]; exact hshr.2.2, hrr5, hun_uw5,
      by rw [hgu5]; exact hgu23_eq⟩
  refine ⟨r_uw.trans r_uw5, by rw [hcv5, hal5, har5]; exact hshr.1,
    by rw [hal5, har5]; exact hshr.2.1, fun l hl pr hmem => ?_,
    hdm5.trans hdm_uw, hoom5.trans hoom_uw,
    by rw [hal5, har5, hshr.2.2]; exact href_uw, by rw [har5]; exact hgarb_fin⟩
  rw [hwv5, hws5] at hmem; rw [hcv5] at hl; exact habs l hl pr hmem

public theorem inst_cw_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {A B : ArrVals} (hcw : CoreWitnessInv F0 F_cur h A)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent)
    (hv : B.values = A.values) (hl : B.level = A.level) (hr : B.reason = A.reason)
    (htr : B.trail = A.trail) (htp : B.trail_pos = A.trail_pos)
    (hft : B.frame_trail = A.frame_trail) (har : B.arena = A.arena)
    (hmw : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode B.arena B.watch_vec B.watch_stk) :
    CoreWitnessInv F0 F_cur h' B :=
  { ext_sound := by rw [hcv]; exact hcw.ext_sound
    inconsistent_sound := by rw [hinc]; exact hcw.inconsistent_sound
    arena := by rw [hcv, hal, har]; exact hcw.arena
    watches := hmw
    srch_ok := by rw [hal, har]; exact hcw.srch_ok
    cur_level_le := by rw [hcl, hte]; exact hcw.cur_level_le
    trail_lits_lt := by rw [hcv, hte, htr]; exact hcw.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact hcw.trail_vars_nodup
    vals_domain := by rw [hcv, hv]; exact hcw.vals_domain
    vals_neg_iff := by rw [hcv, hv]; exact hcw.vals_neg_iff
    trail_vals_true := by rw [hte, hv, htr]; exact hcw.trail_vals_true
    vals_pos_on_trail := by rw [hcv, hte, hv, hl, htr]; exact hcw.vals_pos_on_trail
    vals_lvl_le := by rw [hcv, hcl, hv, hl]; exact hcw.vals_lvl_le
    dec_earliest := by rw [hte, hl, hr, htr]; exact hcw.dec_earliest
    levels_inhabited := by rw [hcl, hte, hl, htr]; exact hcw.levels_inhabited
    vals_level0_sound := by rw [hcv, hv, hl]; exact hcw.vals_level0_sound
    trail_pos_inv := by rw [hte, htr, htp]; exact hcw.trail_pos_inv
    vals_level0_rsn_none := by rw [hcv, hv, hl, hr]; exact hcw.vals_level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hft]; exact hcw.frame_trail_lt
    frame_trail_mono := by rw [hcl, hft]; exact hcw.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, htr, hft, hl]; exact hcw.frame_trail_before_lt
    reason_inv := by rw [hcv, hal, hte, hv, hl, hr, htr, har]; exact hcw.reason_inv
    reason_lit_mem := by rw [hte, hr, htr, har]; exact hcw.reason_lit_mem }

public theorem inst_push_two_rel {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h6 h7 h8 : FullHdr} {vs0 vs6 vs7 vs8 : ArrVals} {e0 e3 : List (BitVec 64)}
    {cref l0 l1 : BitVec 32}
    (r6 : VivRel F0 F_cur hp h0 vs0 e0 h6 vs6 e3) (_hdw0 : DenseWatchLargeOk h0 vs0)
    (hdm6 : h6.dense_mode = 0#64) (hoom6 : h6.oom = 0#64)
    (href6 : cref.toNat ∈ arenaClauseRefs vs6.arena h6.arena_len.toNat)
    (hgarb6 : arenaClauseGarb vs6.arena cref.toNat = false)
    (habs6 : ∀ l < 2 * h6.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs vs6.watch_stk
      (watchOff vs6.watch_vec l) (watchSize vs6.watch_vec l), pr.2 ≠ cref)
    (hl0_lt : l0.toNat < 2 * h6.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h6.cur_vars.toNat)
    (har_l0 : (vs6.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat)
    (har_l1 : (vs6.arena[cref.toNat + 4]?.getD 0#32).toNat = l1.toNat)
    (hl_ne : l0 ≠ l1)
    (hwat7 : WatchesInv F_cur h7.cur_vars.toNat h7.arena_len.toNat h7.wlen.toNat vs7.arena
      vs7.watch_vec vs7.watch_stk)
    (h7_eq : h7 = (h6.set_wlen h7.wlen).set_wusable h7.wusable)
    (vs7_eq : vs7 = { vs6 with
      watch_vec := vs7.watch_vec, watch_stk := vs7.watch_stk, wsort := vs7.wsort })
    (hpw1 : PushWatchPost h6 vs6.watch_vec vs6.watch_stk l0 (l1 &&& 0x7FFFFFFF#32) cref 2#32
      true h7.wlen vs7.watch_vec vs7.watch_stk vs7.wsort)
    (hb7 : DenseHdrBounds h7) (hlen7 : ArrLensOk h7 vivFullArrs vs7)
    (h8_eq : h8 = (h7.set_wlen h8.wlen).set_wusable h8.wusable)
    (vs8_eq : vs8 = { vs7 with
      watch_vec := vs8.watch_vec, watch_stk := vs8.watch_stk, wsort := vs8.wsort })
    (hpw2 : PushWatchPost h7 vs7.watch_vec vs7.watch_stk l1 (l0 &&& 0x7FFFFFFF#32) cref 2#32
      true h8.wlen vs8.watch_vec vs8.watch_stk vs8.wsort)
    (hwat8 : WatchesInv F_cur h8.cur_vars.toNat h8.arena_len.toNat h8.wlen.toNat vs8.arena
      vs8.watch_vec vs8.watch_stk)
    (hb8 : DenseHdrBounds h8) (hlen8 : ArrLensOk h8 vivFullArrs vs8) :
    VivRel F0 F_cur hp h0 vs0 e0 h8 vs8 e3 ∧ h8.cur_level = h6.cur_level := by
  have har7 : vs7.arena = vs6.arena := by rw [vs7_eq]
  have har8 : vs8.arena = vs6.arena := by rw [vs8_eq, vs7_eq]
  have hcfg67 : h6.CfgEq h7 := by rw [h7_eq]; cases h6; rfl
  have hcfg78 : h7.CfgEq h8 := by rw [h8_eq]; cases h7; rfl
  have hcfg68 : h6.CfgEq h8 := hcfg67.trans hcfg78
  have hdm7 : h7.dense_mode = 0#64 := by rw [h7_eq]; exact hdm6
  have hdm8 : h8.dense_mode = 0#64 := by rw [h8_eq]; exact hdm7
  have hoom7 : h7.oom = 0#64 := by rw [h7_eq]; exact hoom6
  have hoom8 : h8.oom = 0#64 := by rw [h8_eq]; exact hoom7
  have hcv7 : h7.cur_vars = h6.cur_vars := by rw [h7_eq]; cases h6; rfl
  have hcv8 : h8.cur_vars = h6.cur_vars := by rw [h8_eq]; cases h7; exact hcv7
  have hal7 : h7.arena_len = h6.arena_len := by rw [h7_eq]; cases h6; rfl
  have hal8 : h8.arena_len = h6.arena_len := by rw [h8_eq]; cases h7; exact hal7
  have hcl7 : h7.cur_level = h6.cur_level := by rw [h7_eq]; cases h6; rfl
  have hcl8 : h8.cur_level = h6.cur_level := by rw [h8_eq]; cases h7; exact hcl7
  have hte7 : h7.trail_end = h6.trail_end := by rw [h7_eq]; cases h6; rfl
  have hte8 : h8.trail_end = h6.trail_end := by rw [h8_eq]; cases h7; exact hte7
  have hinc7 : h7.inconsistent = h6.inconsistent := by rw [h7_eq]; cases h6; rfl
  have hinc8 : h8.inconsistent = h6.inconsistent := by rw [h8_eq]; cases h7; exact hinc7
  have hmw6 : WatchesInv F_cur h6.cur_vars.toNat h6.arena_len.toNat h6.wlen.toNat vs6.arena
      vs6.watch_vec vs6.watch_stk := by
    have := r6.core.watches; simp only [ModeWatchesInv, hdm6, ↓reduceIte] at this; exact this
  have hmw8 : ModeWatchesInv F_cur h8.cur_vars.toNat h8.arena_len.toNat h8.wlen.toNat
      h8.dense_mode vs8.arena vs8.watch_vec vs8.watch_stk := by
    simp only [ModeWatchesInv, hdm8, ↓reduceIte]; exact hwat8
  have hcw8 : CoreWitnessInv F0 F_cur h8 vs8 :=
    inst_cw_with_watches r6.core hcv8 hal8 hte8 hcl8 hinc8
      (by rw [vs8_eq, vs7_eq]) (by rw [vs8_eq, vs7_eq]) (by rw [vs8_eq, vs7_eq])
      (by rw [vs8_eq, vs7_eq]) (by rw [vs8_eq, vs7_eq]) (by rw [vs8_eq, vs7_eq]) har8 hmw8
  have hfd8 : VivFrameDecOk h8 vs8 :=
    viv_frameDecOk_congr r6.fdec (by rw [hcl8]; exact Nat.le_refl _) hcv8 (by rw [vs8_eq, vs7_eq])
      (by rw [vs8_eq, vs7_eq]) (by rw [vs8_eq, vs7_eq]) (by rw [vs8_eq, vs7_eq])
  have hdw68 : DenseWatchLargeOk h6 vs6 → DenseWatchLargeOk h8 vs8 := fun hdw6 =>
    viv_denseWatchLargeOk_push_two_ok habs6 hdw6 hdm6 hoom6 href6 hgarb6
      (fun _ _ _ => rfl) har7 har8 hl0_lt hl1_lt har_l0 har_l1 hl_ne hmw6 hpw1
      hcv7 hal7 hdm7 hoom7 hwat7 hpw2 hcv8 hal8 hdm8 hoom8
  have hmv68 : h8.max_vars = h6.max_vars := congrArg FullHdrCfg.max_vars hcfg68
  have h7_un : ∀ a, a ∉ vivFullArrs → vs7.get a = vs6.get a := fun a ha => by
    rw [vs7_eq]
    show (((vs6.set .watch_vec vs7.watch_vec).set .watch_stk vs7.watch_stk).set
      .wsort vs7.wsort).get a = vs6.get a
    exact (ArrVals.get_set_of_not_mem (a := .wsort) (by decide) ha).trans <|
      (ArrVals.get_set_of_not_mem (a := .watch_stk) (by decide) ha).trans <|
        ArrVals.get_set_of_not_mem (a := .watch_vec) (by decide) ha
  have h8_un : ∀ a, a ∉ vivFullArrs → vs8.get a = vs7.get a := fun a ha => by
    rw [vs8_eq]
    show (((vs7.set .watch_vec vs8.watch_vec).set .watch_stk vs8.watch_stk).set
      .wsort vs8.wsort).get a = vs7.get a
    exact (ArrVals.get_set_of_not_mem (a := .wsort) (by decide) ha).trans <|
      (ArrVals.get_set_of_not_mem (a := .watch_stk) (by decide) ha).trans <|
        ArrVals.get_set_of_not_mem (a := .watch_vec) (by decide) ha
  have r68 : VivRel F0 F_cur hp h6 vs6 e3 h8 vs8 e3 :=
    ⟨hcfg68, r6.m6, vivM6Rel_refl e3, hb8, viv_capBounds_of_cfgEq hcfg68 r6.cap, hlen8, hcw8,
      hfd8, by rw [hal8, har8]; exact r6.nodup,
      by rw [hmv68, vs8_eq, vs7_eq]; exact r6.lm, by rw [hmv68, vs8_eq, vs7_eq]; exact r6.mrk,
      hdm8, hcv8, by rw [h8_eq, h7_eq]; cases h6; cases h7; rfl,
      by rw [h8_eq, h7_eq]; cases h6; cases h7; exact Nat.le_refl _,
      hal8, by rw [h8_eq, h7_eq]; cases h6; cases h7; rfl,
      by rw [h8_eq, h7_eq]; cases h6; cases h7; rfl,
      by rw [h8_eq, h7_eq]; cases h6; cases h7; rfl,
      by rw [h8_eq, h7_eq]; cases h6; cases h7; rfl, hdw68,
      by rw [hal8, har8], by rw [vs8_eq, vs7_eq],
      fun a ha => (h8_un a ha).trans (h7_un a ha),
      by rw [vs8_eq, vs7_eq]⟩
  exact ⟨r6.trans r68, hcl8⟩

public theorem inst_oom_ret2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 e0 h' vs' ext' →
      (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rr, ()) m')
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hm : (Eq ((h.set_oom 1#64).At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet (h.set_oom 1#64) vivFullArrs vs ⋆ R) m) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.ret (Arg.imm 2, ())) Blocks.nil) fun J =>
      dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      dfv (OpCode.cmp .ne i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.call "kissat_backtrack" (as := [i64, i64]) (bs := [])
           (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.jump J.fst ())
        (Expr.jump J.fst ())) m := by
  have ro : VivRel F0 F_cur hp h0 vs0 e0 (h.set_oom 1#64) vs e := inst_rel_oom_hdr r
  refine wp_join0 (fun m' => ∃ h' vs', VivRel F0 F_cur hp h0 vs0 e0 h' vs' e ∧
      h'.cur_level.toNat ≤ h0.cur_level.toNat ∧
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ m' ⟨h', vs', r', hcl', _⟩; rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hQ' 2#64 e h' vs' m' r' (fun h => absurd h (by decide)) hcl'
          (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide)) (by assumption)
  · intro _ hJ; dsimp only [dfv]
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine inst_bt_rel_call_wp hBt (Arg.imm 0) ro hm _ fun h' vs' m' r' hcl' _ _ _ hm' => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              have h0i : (Arg.imm 0 : Arg Val i64).val.toNat = 0 := rfl
              exact ⟨h', vs', r', by rw [hcl', h0i, Nat.min_zero]; exact Nat.zero_le _, hm'⟩
      · ftactic => exact ⟨h.set_oom 1#64, vs, ro, hcl, hm⟩

public theorem inst_flags_loop_i32_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fl_ptr ar_ptr : BitVec 64} {cref old_sz : BitVec 32}
    {Js_out : Cont [i32]} {ar fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {mv : Nat}
    (hfl : fl.length = mv) (_hmv : mv < 2 * dimacsBound)
    (har_bd : cref.toNat + 3 + old_sz.toNat ≤ ar.length)
    (_har_max : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < ar.length,
      ar[cref.toNat + 3 + k].toNat < 2 * mv)
    (hm : (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hJs : ∀ (k : BitVec 32) (fl' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = fl.length →
      (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' →
      Js_out (k, ()) m') :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun J => Blocks.cons (fun p =>
      dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var p.fst, Arg.var old_sz, ()) fun p1 =>
      Expr.jnz (Arg.var p1.fst)
        (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p2 =>
         dfv (OpCode.add i64) (Arg.var p2.fst, Arg.imm 3, ()) fun p3 =>
         dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p4 =>
         dfv (OpCode.add i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 =>
         dfv (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 =>
         dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p6.fst, ()) fun p7 =>
         Expr.load i32 (Arg.var p7.fst) fun ld =>
         dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p8 =>
         dfv (OpCode.zext 32 64) (Arg.var p8.fst, ()) fun p9 =>
         dfv (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, ()) fun p10 =>
         dfv (OpCode.add i64) (Arg.var fl_ptr, Arg.var p10.fst, ()) fun p11 =>
         dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p12 =>
         dfv (OpCode.zext 32 64) (Arg.var p12.fst, ()) fun p13 =>
         dfv (OpCode.mul i64) (Arg.var p13.fst, Arg.imm 4, ()) fun p14 =>
         dfv (OpCode.add i64) (Arg.var fl_ptr, Arg.var p14.fst, ()) fun p15 =>
         Expr.load i32 (Arg.var p15.fst) fun ldfl =>
         dfv (OpCode.or i32) (Arg.var ldfl, Arg.imm 16, ()) fun p16 =>
         Expr.store (Arg.var p16.fst) (Arg.var p11.fst)
           (dfv (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ()) fun p17 =>
            Expr.jump J.fst (Arg.var p17.fst, ())))
        (Expr.jump Js_out (Arg.var p.fst, ()))) Blocks.nil)
      fun J => Expr.jump J.fst (Arg.imm 0, ())) m := by
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mo => ∃ fl' : List (BitVec 32), k.toNat ≤ old_sz.toNat ∧
      fl'.length = fl.length ∧ (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl' ⋆ R) mo)
    (fun (k, ()) _ => old_sz.toNat - k.toNat) (fun J hJ => hJ (0#32, ()) m
      ⟨fl, Nat.zero_le _, rfl, hm⟩) (fun J (k, ()) mo ⟨fl', hk, hfl', hmo⟩ hrec => ?_)
  rw [Blocks.get_here]; dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc : k.toNat < old_sz.toNat := by assumption
        have hk_ar : cref.toNat + 3 + k.toNat < ar.length := by omega
        have hlt_v := hlits k.toNat hc hk_ar
        have hv_lt : (ar[cref.toNat + 3 + k.toNat]'hk_ar >>> 1#32).toNat < fl'.length := by
          change (ar[cref.toNat + 3 + k.toNat]'hk_ar >>> (1#32).toNat).toNat < _
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change _ / 2 ^ 1 < _; omega
        have hadd : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
        sym =>
          fsteps_nogrp
          · ftactic => simp [hadd]; omega
          · ftactic =>
              rename_i pk _ hpk hm_st
              exact ⟨pk, by simp [hadd]; omega, hpk.trans hfl', by framecalc using hm_st⟩
    · ftactic => exact hJs k fl' mo hfl' hmo

public theorem inst_mark_added_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp : BitVec 64} {cref new_sz nh1 : BitVec 32} {ki : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivFullArrs vs)
    (har_bd : cref.toNat + 3 + new_sz.toNat ≤ vs.arena.length)
    (_har_max : cref.toNat + 3 + new_sz.toNat < 2 * dimacsBound)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (K : Expr Val Cont [i64])
    (hK : ∀ (fl' gu' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = vs.flags.length → gu'.length = 64 → gu'[23]? = vs.glue_used[23]? →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
        ArrSet h vivFullArrs { vs with flags := fl', glue_used := gu' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ => K) Blocks.nil)
      fun Jout =>
      dfv (OpCode.and i32) (Arg.var nh1, Arg.imm 4194304, ()) fun p =>
      dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var p.fst, Arg.imm 0, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group (sig := [[i32]]) (fun J => Blocks.cons (fun pk =>
           dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var pk.fst, Arg.var new_sz, ())
             fun p1 =>
           Expr.jnz (Arg.var p1.fst)
             (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p2 =>
              dfv (OpCode.add i64) (Arg.var p2.fst, Arg.imm 3, ()) fun p3 =>
              dfv (OpCode.zext 32 64) (Arg.var pk.fst, ()) fun p4 =>
              dfv (OpCode.add i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 =>
              dfv (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 =>
              dfv (OpCode.add i64) (Arg.var h.arena, Arg.var p6.fst, ()) fun p7 =>
              Expr.load i32 (Arg.var p7.fst) fun ld =>
              Expr.call "kissat_mark_added_literal" (as := [i64, i32]) (bs := [])
                (Arg.var hp, Arg.var ld, ()) fun _ =>
              dfv (OpCode.add i32) (Arg.var pk.fst, Arg.imm 1, ()) fun p8 =>
              Expr.jump J.fst (Arg.var p8.fst, ()))
             (Expr.jump Jout.fst (Arg.var pk.fst, ()))) Blocks.nil)
         fun J => Expr.jump J.fst (Arg.imm 0, ()))
        (Expr.jump Jout.fst (Arg.var ki, ()))) m := by
  refine wp_join_group (ts := [i32])
    (fun (_, ()) mo => ∃ (fl' gu' : List (BitVec 32)),
      fl'.length = vs.flags.length ∧ gu'.length = 64 ∧ gu'[23]? = vs.glue_used[23]? ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
        ArrSet h vivFullArrs { vs with flags := fl', glue_used := gu' } ⋆ R) mo)
    (fun _ (_, ()) mo ⟨fl', gu', hfl', hgu', hgu23, hmo⟩ => by
      rw [Blocks.get_here]; exact hK fl' gu' mo hfl' hgu' hgu23 hmo)
    (fun _ hJout => ?_)
  dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i32])
          (fun (k, ()) mo => ∃ fl' gu', k.toNat ≤ new_sz.toNat ∧
            fl'.length = vs.flags.length ∧ gu'.length = 64 ∧ gu'[23]? = vs.glue_used[23]? ∧
            (Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆
              ArrSet h vivFullArrs { vs with flags := fl', glue_used := gu' } ⋆ R) mo)
          (fun (k, ()) _ => new_sz.toNat - k.toNat)
          (fun _ hJ => hJ (0#32, ()) m
            ⟨vs.flags, vs.glue_used, Nat.zero_le _, rfl, hlen .glue_used (by decide), rfl, hm⟩)
          (fun _ (k, ()) mo ⟨fl', gu', hk, hfl', hgu', hgu23, hmo⟩ hrec => ?_)
        rw [Blocks.get_here]; dsimp only [dfv]
        have hm_ar := inst_view_ar (vs := { vs with flags := fl', glue_used := gu' }) hmo
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < new_sz.toNat := by assumption
              have hlen_m : ArrLensOk h vivFullArrs { vs with flags := fl', glue_used := gu' } :=
                ArrLensOk.set_eq (a := .glue_used) (xs := gu')
                  (ArrLensOk.set_eq (a := .flags) (xs := fl') hlen hfl')
                  (hgu'.trans (hlen .glue_used (by decide)).symm)
              refine inst_mark_added_raw_call_wp hMarkAdded _ hb hlen_m (inst_fold_ar hm_ar) _
                fun fl'' gu'' m' hfl'' hgu'' hgu23'' hm' => ?_
              have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
              sym =>
                fsteps_nogrp
                · ftactic => simp [hk1]; omega
                · ftactic => exact ⟨fl'', gu'', by simp [hk1]; omega, hfl''.trans hfl', hgu'',
                    hgu23''.trans hgu23, hm'⟩
          · ftactic => exact ⟨fl', gu', hfl', hgu', hgu23, inst_fold_ar hm_ar⟩
    · ftactic => exact ⟨vs.flags, vs.glue_used, rfl, hlen .glue_used (by decide), rfl, hm⟩

public theorem inst_uw_rel {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h3c : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)}
    {wus4 : BitVec 64} {wv4 ws4 fl0' : List (BitVec 32)}
    (r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3)
    (hdw4 : DenseWatchLargeOk h3c { vs3 with watch_vec := wv4, watch_stk := ws4 })
    (hb_uw : DenseHdrBounds (h3c.set_wusable wus4))
    (hlen_uw : ArrLensOk (h3c.set_wusable wus4) vivCommitArrs
      { vs3 with watch_vec := wv4, watch_stk := ws4 })
    (hmw_uw : ModeWatchesInv F_cur (h3c.set_wusable wus4).cur_vars.toNat
      (h3c.set_wusable wus4).arena_len.toNat (h3c.set_wusable wus4).wlen.toNat
      (h3c.set_wusable wus4).dense_mode vs3.arena wv4 ws4)
    (hfl0' : fl0'.length = vs3.flags.length) :
    VivRel F0 F_cur hp h0 vs0 e0 (h3c.set_wusable wus4)
      { vs3 with flags := fl0', watch_vec := wv4, watch_stk := ws4 } e3 := by
  let h_uw := h3c.set_wusable wus4
  let vs_uw' := ((vs3.set .flags fl0').set .watch_vec wv4).set .watch_stk ws4
  have hcfg : h3c.CfgEq h_uw := by cases h3c; rfl
  have hmv_uw : (h3c.set_wusable wus4).max_vars = h3c.max_vars := by cases h3c; rfl
  have hcw : CoreWitnessInv F0 F_cur h_uw vs_uw' :=
    inst_cw_with_watches r3c.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hmw_uw
  have hfd : VivFrameDecOk h_uw vs_uw' :=
    viv_frameDecOk_congr r3c.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl
  have hdw : DenseWatchLargeOk h3c vs3 → DenseWatchLargeOk h_uw vs_uw' := fun _ =>
    viv_denseWatchLargeOk_of_arenaKeep hdw4 rfl rfl rfl (fun ho => ho) rfl rfl rfl
      (fun _ _ => ⟨rfl, rfl, rfl⟩)
  have hlen_uw' : ArrLensOk h_uw vivCommitArrs vs_uw' :=
    ArrLensOk.set_eq (a := .flags) (xs := fl0') hlen_uw hfl0'
  have hun_uw' : ∀ {sub : List ArrayFieldTag},
      .flags ∈ sub → .watch_vec ∈ sub → .watch_stk ∈ sub →
      ∀ a, a ∉ sub → vs_uw'.get a = vs3.get a := fun hf hwv hws _ hn =>
    (ArrVals.get_set_of_not_mem (a := .watch_stk) hws hn).trans <|
    (ArrVals.get_set_of_not_mem (a := .watch_vec) hwv hn).trans <|
      ArrVals.get_set_of_not_mem (a := .flags) hf hn
  exact r3c.trans ⟨hcfg, r3c.m6, vivM6Rel_refl e3, hb_uw, viv_capBounds_of_cfgEq hcfg r3c.cap,
    viv_arrLensOk_merge hcfg r3c.lens hlen_uw'
      (hun_uw' (by decide) (by decide) (by decide)),
    hcw, hfd, r3c.nodup, by rw [hmv_uw]; exact r3c.lm, by rw [hmv_uw]; exact r3c.mrk,
    r3c.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, hdw, rfl, rfl,
    hun_uw' (by decide) (by decide) (by decide), rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
