/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Congruence Top-Level Helpers (`Proofs.Congruence.CongTopHelpers`)

`ArrSet` carving helpers for `congAllArrs`, `CongCoreState` transition lemmas across all
top-level sub-calls and direct array mutations, and pure hash/queue layout arithmetic lemmas for
`kissat_congruence`. Zero `FullMem`, zero `public section`, zero `Proof.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 0. Pure Kernel Micro-Kit -/

section Kit
private theorem cg_carve1 (h : FullHdr) (vs : ArrVals) (a : ArrayFieldTag)
    (hsub : [a] ⊆ congAllArrs) :
    ArrSet h congAllArrs vs =
      (arrAtom h a vs ⋆ ArrSet h (congAllArrs.filter (· ∉ [a])) vs) := by
  rw [ArrSet.carve [a] hsub congAllArrs_nodup (List.Pairwise.cons (fun _ h => nomatch h) .nil),
    ArrSet.cons, ArrSet.nil, sep_emp]
private theorem cg_carve2 (h : FullHdr) (vs : ArrVals) (a b : ArrayFieldTag)
    (hsub : [a, b] ⊆ congAllArrs) (hnd : ([a, b] : List ArrayFieldTag).Nodup) :
    ArrSet h congAllArrs vs =
      (arrAtom h a vs ⋆ arrAtom h b vs ⋆ ArrSet h (congAllArrs.filter (· ∉ [a, b])) vs) := by
  rw [ArrSet.carve [a, b] hsub congAllArrs_nodup hnd,
    ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
private theorem cg_carve_app1 (h : FullHdr) (vs : ArrVals) (base : List ArrayFieldTag)
    (b : ArrayFieldTag) (hsub : base ++ [b] ⊆ congAllArrs) (hnd : (base ++ [b]).Nodup) :
    ArrSet h congAllArrs vs =
      (ArrSet h base vs ⋆ arrAtom h b vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ base ++ [b])) vs) := by
  rw [ArrSet.carve (base ++ [b]) hsub congAllArrs_nodup hnd,
    ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp]
private theorem cg_2x_add1_lt {a b : Nat} (h : a < 2 * b) : 2 * a + 1 < 4 * b :=
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact h1)
private theorem cg_odd_ne_even (a b : Nat) : 2 * a + 1 ≠ 2 * b := fun e => by
  have hm := congrArg (· % 2) e
  rw [Nat.mul_mod_right, Nat.mul_add_mod] at hm; exact absurd hm (by decide)
private theorem cg_2x1_ne_of_ne {a b : Nat} (h : b ≠ a) : 2 * a + 1 ≠ 2 * b + 1 := fun e =>
  h (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel e)).symm
private theorem cg_lt_add3_of_le {a b k : Nat} (hk : k < 3) (h : a + 3 ≤ b) : a + k < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h
private theorem cg_add_lt_of_add3_le {a s k b : Nat} (hk : k < s) (h : a + 3 + s ≤ b) :
    a + 3 + k < b := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (a + 3)) h
private theorem cg_lt_of_add3_le {a s b : Nat} (h : a + 3 + s ≤ b) : a < b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
    (Nat.le_trans (Nat.le_add_right _ _) h)
private theorem cg_add1_lt_of_add3_le {a s b : Nat} (h : a + 3 + s ≤ b) : a + 1 < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) a)
    (Nat.le_trans (Nat.le_add_right _ _) h)
private theorem cg_add2_lt_of_add3_le {a s b : Nat} (h : a + 3 + s ≤ b) : a + 2 < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) a)
    (Nat.le_trans (Nat.le_add_right _ _) h)
private theorem cg_lt_pow32_of_dimacs {n : Nat} (h : n < dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem cg_witness_congr_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (w : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent = h.inconsistent)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv.symm ▸ w.ext_sound
    inconsistent_sound := hinc.symm ▸ w.inconsistent_sound
    arena := by rw [hcv, hal, har]; exact w.arena
    watches := hwt'
    cur_level_le := by rw [hcl, hte]; exact w.cur_level_le
    trail_lits_lt := by rw [hcv, hte, htr]; exact w.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact w.trail_vars_nodup
    vals_domain := by rw [hcv, hva]; exact w.vals_domain
    vals_neg_iff := by rw [hcv, hva]; exact w.vals_neg_iff
    trail_vals_true := by rw [hte, hva, htr]; exact w.trail_vals_true
    vals_pos_on_trail := by rw [hcv, hte, hva, hlv, htr]; exact w.vals_pos_on_trail
    vals_lvl_le := by rw [hcv, hcl, hva, hlv]; exact w.vals_lvl_le
    dec_earliest := by rw [hte, hlv, htr, hrs]; exact w.dec_earliest
    levels_inhabited := by rw [hcl, hte, hlv, htr]; exact w.levels_inhabited
    vals_level0_sound := by rw [hcv, hva, hlv]; exact w.vals_level0_sound
    trail_pos_inv := by rw [hte, htp, htr]; exact w.trail_pos_inv
    vals_level0_rsn_none := by rw [hcv, hva, hlv, hrs]; exact w.vals_level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hft]; exact w.frame_trail_lt
    frame_trail_mono := by rw [hcl, hft]; exact w.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, hft, hlv, htr]; exact w.frame_trail_before_lt
    reason_inv := by rw [hcv, hal, hte, htr, hrs, hlv, hva, har]; exact w.reason_inv
    reason_lit_mem := by rw [hte, htr, hrs, har]; exact w.reason_lit_mem
    srch_ok := by rw [hal, har]; exact w.srch_ok }
private theorem cg_set_ne_of_lt {α : Type} {xs : List α} {a b : Nat} {v : α} (h : a < b) :
    (xs.set b v)[a]? = xs[a]? := List.getElem?_set_ne (Nat.ne_of_gt h)
private theorem cg_set_ne_of_gt {α : Type} {xs : List α} {a b : Nat} {v : α} (h : b < a) :
    (xs.set b v)[a]? = xs[a]? := List.getElem?_set_ne (Nat.ne_of_lt h)
private theorem cg_set_self_len {α : Type} {xs : List α} {a n : Nat} {v : α}
    (hlen : xs.length = n) (ha : a < n) : (xs.set a v)[a]? = some v :=
  List.getElem?_set_self (hlen.symm ▸ ha)
private theorem cg_set10_len {α : Type} (xs : List α) (c : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : α) :
    ((((((((((xs.set c w0).set (c + 1) w1).set (c + 2) w2).set (c + 3) w3).set (c + 4) w4).set
      (c + 5) w5).set (c + 6) w6).set (c + 7) w7).set (c + 8) w8).set (c + 9) w9).length =
      xs.length := by
  repeat rw [List.length_set]
private theorem cg_set10_ne_lt {α : Type} (xs : List α) {c idx : Nat} (h : idx < c)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : α) :
    ((((((((((xs.set c w0).set (c + 1) w1).set (c + 2) w2).set (c + 3) w3).set (c + 4) w4).set
      (c + 5) w5).set (c + 6) w6).set (c + 7) w7).set (c + 8) w8).set (c + 9) w9)[idx]? =
      xs[idx]? := by
  have hk : ∀ k, idx < c + k := fun k => Nat.lt_of_lt_of_le h (Nat.le_add_right c k)
  rw [cg_set_ne_of_lt (hk 9), cg_set_ne_of_lt (hk 8), cg_set_ne_of_lt (hk 7),
    cg_set_ne_of_lt (hk 6), cg_set_ne_of_lt (hk 5), cg_set_ne_of_lt (hk 4),
    cg_set_ne_of_lt (hk 3), cg_set_ne_of_lt (hk 2), cg_set_ne_of_lt (hk 1),
    cg_set_ne_of_lt h]
private theorem cg_set10_ne_ge {α : Type} (xs : List α) {c idx : Nat} (h : c + 10 ≤ idx)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : α) :
    ((((((((((xs.set c w0).set (c + 1) w1).set (c + 2) w2).set (c + 3) w3).set (c + 4) w4).set
      (c + 5) w5).set (c + 6) w6).set (c + 7) w7).set (c + 8) w8).set (c + 9) w9)[idx]? =
      xs[idx]? := by
  have hk : ∀ k, k < 10 → c + k < idx := fun k hk =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk c) h
  rw [cg_set_ne_of_gt (hk 9 (by decide)), cg_set_ne_of_gt (hk 8 (by decide)),
    cg_set_ne_of_gt (hk 7 (by decide)), cg_set_ne_of_gt (hk 6 (by decide)),
    cg_set_ne_of_gt (hk 5 (by decide)), cg_set_ne_of_gt (hk 4 (by decide)),
    cg_set_ne_of_gt (hk 3 (by decide)), cg_set_ne_of_gt (hk 2 (by decide)),
    cg_set_ne_of_gt (hk 1 (by decide)),
    cg_set_ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 10)) h)]
private theorem cg_sub_add_cancel_ge {a b c : Nat} (h : b + c ≤ a) : a - b - c + c = a - b :=
  Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.add_comm b c ▸ h))
private theorem cg_sub_sub_add_eq {a b c : Nat} (h : b + c ≤ a) :
    a - (b + c) + c = a - b := by
  rw [Nat.sub_add_eq]; exact cg_sub_add_cancel_ge h
end Kit

/-! ## 1. `ArrSet` Carving Helpers for `congAllArrs` -/

public theorem cg_carve_extractBins (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congExtractBinsArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congExtractBinsArrs)) vs) :=
  ArrSet.carve congExtractBinsArrs congExtractBinsArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_extractGates (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congExtractGatesArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs) :=
  ArrSet.carve congExtractGatesArrs congExtractGatesArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_extractItes (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congExtractItesArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congExtractItesArrs)) vs) :=
  ArrSet.carve congExtractItesArrs congExtractItesArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_denseProp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h densePropArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ densePropArrs)) vs) :=
  ArrSet.carve densePropArrs densePropArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_findUnits (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congFindUnitsArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs) :=
  ArrSet.carve congFindUnitsArrs congFindUnitsArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_worklist (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congEvalGateArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congEvalGateArrs)) vs) :=
  ArrSet.carve congEvalGateArrs congEvalGateArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_fwdSubsume (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congFwdSubsumeArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vs) :=
  ArrSet.carve congFwdSubsumeArrs congFwdSubsumeArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h watchPushArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ watchPushArrs)) vs) :=
  ArrSet.carve watchPushArrs watchPushArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs) :=
  cg_carve1 h vs .arena (by decide)

public theorem cg_carve_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.repr])) vs) :=
  cg_carve1 h vs .repr (by decide)

public theorem cg_carve_tmk (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs) :=
  cg_carve1 h vs .tarjan_mark (by decide)

public theorem cg_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.scratch_buf])) vs) :=
  cg_carve1 h vs .scratch_buf (by decide)

public theorem cg_carve_attach (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.arena, .values])) vs) :=
  cg_carve2 h vs .arena .values (by decide) (by decide)

public theorem cg_carve_flush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs) :=
  cg_carve2 h vs .watch_vec .watch_stk (by decide) (by decide)

public theorem cg_carve_vals_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i8) h.values vs.values ⋆
        array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vs) :=
  cg_carve2 h vs .values .repr (by decide) (by decide)

public theorem cg_carve_flushBins (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h collectFlushArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ collectFlushArrs)) vs) :=
  ArrSet.carve collectFlushArrs (by decide) congAllArrs_nodup (by decide)

public theorem cg_carve_saveBins_with (h : FullHdr) (vs : ArrVals) (b : ArrayFieldTag)
    (hb : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag)) :
    ArrSet h congAllArrs vs =
      (ArrSet h congSaveClearBinsArrs vs ⋆ arrAtom h b vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs) := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact cg_carve_app1 h vs congSaveClearBinsArrs .arena (by decide) (by decide)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact cg_carve_app1 h vs congSaveClearBinsArrs .red_refs (by decide) (by decide)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact cg_carve_app1 h vs congSaveClearBinsArrs .work_stk1 (by decide) (by decide)
      · cases hb

public theorem cg_carve_restoreBins_with (h : FullHdr) (vs : ArrVals) (b : ArrayFieldTag)
    (hb : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag)) :
    ArrSet h congAllArrs vs =
      (ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆ arrAtom h b vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [b])) vs) := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact cg_carve_app1 h vs (congRestoreBinsArrs ++ [.wsort]) .arena (by decide) (by decide)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact cg_carve_app1 h vs (congRestoreBinsArrs ++ [.wsort]) .red_refs (by decide) (by decide)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact cg_carve_app1 h vs (congRestoreBinsArrs ++ [.wsort]) .work_stk1
          (by decide) (by decide)
      · cases hb

/-! ## 2. `CongCoreState` Transition Lemmas on `congAllArrs` -/

public theorem cg_core_congr_set_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals}
    (hdc : CongDenseCore F0 F_cur h vs) (hhdr : UnitHdrFrame h h')
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hpr : h'.propagated = h.propagated) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent = h.inconsistent) (hcl : h'.cur_level = h.cur_level)
    (hfr : h'.first_reducible = h.first_reducible) :
    CongDenseCore F0 F_cur h' vs :=
  cg_congDenseCore_congr hdc hhdr.cfg hhdr.cur_vars hhdr.arena_len hfr hwl hdm
    (hcl ▸ hdc.cur_level_zero) hte hpr (hinc.symm ▸ hdc.witness.inconsistent_sound)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem cg_coreState_set_triv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hpr : h'.propagated = h.propagated) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent = h.inconsistent) (hcl : h'.cur_level = h.cur_level)
    (hfr : h'.first_reducible = h.first_reducible) :
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs :=
  ⟨fun a ha => expectedArrLen_congr_hdr hhdr.cfg a ▸ hst.arr_lens a ha,
    cg_core_congr_set_hdr hst.core hhdr hwl hdm hpr hte hinc hcl hfr,
    hst.hdr.trans hhdr, hhdr.arena_len.symm ▸ hst.arena_refs,
    hhdr.cur_vars.symm ▸ hst.repr_inv, hst.glue_used23_eq⟩

public theorem cg_coreState_with_ant_res {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (ant' res' : BitVec 64) :
    let h' := (h.set_ant_sz ant').set_res_sz res'
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs :=
  cg_coreState_set_triv hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl

public theorem cg_coreState_with_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (oom' : BitVec 64) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_oom oom') vs0 vs :=
  cg_coreState_set_triv hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl

public theorem cg_coreState_with_num_irred {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (ni' : BitVec 64) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_num_irred ni') vs0 vs :=
  cg_coreState_set_triv hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl

public theorem cg_coreState_rebase {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 ha hb : FullHdr} {vs0 vsa vsb : ArrVals}
    (ha_st : CongCoreState F0 F_cur big h0 ha vs0 vsa)
    (hb_st : CongCoreState F0 F_cur big ha hb vsa vsb) :
    CongCoreState F0 F_cur big h0 hb vs0 vsb :=
  ⟨hb_st.arr_lens, hb_st.core, ha_st.hdr.trans hb_st.hdr,
    hb_st.arena_refs.trans ha_st.arena_refs, hb_st.repr_inv,
    hb_st.glue_used23_eq.trans ha_st.glue_used23_eq⟩

public theorem cg_coreState_set_arr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hna : a ∈ ([.tarjan_mark, .scratch_buf] : List ArrayFieldTag))
    (hlen : xs.length = expectedArrLen h a) :
    CongCoreState F0 F_cur congAllArrs h0 h vs0 (vs.set a xs) := by
  let vs' := vs.set a xs
  have hun : ∀ b, b ≠ a → vs'.get b = vs.get b := fun b hb => ArrVals.get_set_ne vs hb xs
  have hne : ∀ b ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .arena, .watch_vec, .watch_stk, .repr, .glue_used] : List ArrayFieldTag), b ≠ a := by
    intro b hb he; subst he
    rcases List.mem_cons.mp hna with rfl | hna2
    · revert hb; decide
    · rcases List.mem_cons.mp hna2 with rfl | hna3
      · revert hb; decide
      · cases hna3
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (hne .values (by decide))) (hun .level (hne .level (by decide)))
    (hun .reason (hne .reason (by decide))) (hun .trail (hne .trail (by decide)))
    (hun .trail_pos (hne .trail_pos (by decide)))
    (hun .frame_trail (hne .frame_trail (by decide)))
    (hun .arena (hne .arena (by decide))) (hun .watch_vec (hne .watch_vec (by decide)))
    (hun .watch_stk (hne .watch_stk (by decide)))
  have har_eq : vs'.arena = vs.arena := hun .arena (hne .arena (by decide))
  have hrp_eq : vs'.repr = vs.repr := hun .repr (hne .repr (by decide))
  have hgu_eq : vs'.glue_used = vs.glue_used := hun .glue_used (hne .glue_used (by decide))
  exact ⟨cg_arrLensOk_set hst.arr_lens hlen, hcore', hst.hdr,
    har_eq.symm ▸ hst.arena_refs, hrp_eq.symm ▸ hst.repr_inv, hgu_eq.symm ▸ hst.glue_used23_eq⟩

public theorem cg_coreState_of_extractGates {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (rsz' : BitVec 64) (hlen_eg : ArrLensOk (h.set_res_sz rsz') congExtractGatesArrs vs')
    (har : vs'.arena = vs.arena) (hval : vs'.values = vs.values)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    let h' := h.set_res_sz rsz'
    let vs_m := cgOverlay congExtractGatesArrs vs' vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs_m := by
  intro h' vs_m
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq : ∀ a ∈ congExtractGatesArrs, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ congExtractGatesArrs, vs_m a = vs a := fun a ha => cgOverlay_not_mem ha
  have har_m : vs_m.arena = vs.arena := (heq .arena (by decide)).trans har
  have hcore' := cg_congDenseCore_congr hst.core hhdr.cfg rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    ((heq .values (by decide)).trans hval) (hne .level (by decide)) (hne .reason (by decide))
    (hne .trail (by decide)) (hne .trail_pos (by decide)) (hne .frame_trail (by decide))
    har_m ((heq .watch_vec (by decide)).trans hwv) ((heq .watch_stk (by decide)).trans hws)
  have hrp_m : vs_m.repr = vs.repr := hne .repr (by decide)
  have hgu_m : vs_m.glue_used = vs.glue_used := hne .glue_used (by decide)
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_eg hst.arr_lens, hcore', hst.hdr.trans hhdr,
    har_m.symm ▸ hst.arena_refs, hrp_m.symm ▸ hst.repr_inv, hgu_m.symm ▸ hst.glue_used23_eq⟩

public theorem cg_coreState_of_extractItes {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals}
    {wlen' wu' oom' : BitVec 64}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hdb' : DenseHdrBounds (((h.set_wlen wlen').set_wusable wu').set_oom oom'))
    (hlen_ei : ArrLensOk (((h.set_wlen wlen').set_wusable wu').set_oom oom')
      congExtractItesArrs vs')
    (hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (hval : vs'.values = vs.values) (har : vs'.arena = vs.arena) :
    let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
    let vs_m := cgOverlay congExtractItesArrs vs' vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs_m := by
  intro h' vs_m
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq : ∀ a ∈ congExtractItesArrs, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ congExtractItesArrs, vs_m a = vs a := fun a ha => cgOverlay_not_mem ha
  have har_m : vs_m.arena = vs.arena := (heq .arena (by decide)).trans har
  have hwv_m : vs_m.watch_vec = vs'.watch_vec := heq .watch_vec (by decide)
  have hws_m : vs_m.watch_stk = vs'.watch_stk := heq .watch_stk (by decide)
  have hrp_m : vs_m.repr = vs.repr := hne .repr (by decide)
  have hgu_m : vs_m.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hwt_m : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_m.arena vs_m.watch_vec vs_m.watch_stk := by
    change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs_m.arena vs_m.watch_vec vs_m.watch_stk
    rw [har_m, hwv_m, hws_m, ← har]; exact hmw'
  have hw' := cg_witness_congr_watches (h' := h') hst.core.witness rfl rfl rfl rfl rfl
    ((heq .values (by decide)).trans hval) (hne .level (by decide)) (hne .reason (by decide))
    (hne .trail (by decide)) (hne .trail_pos (by decide)) (hne .frame_trail (by decide))
    har_m hwt_m
  have hcore' : CongDenseCore F0 F_cur h' vs_m :=
    ⟨hdb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw',
      har_m.symm ▸ hst.core.nodup, har_m.symm ▸ hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_ei hst.arr_lens, hcore', hst.hdr.trans hhdr,
    har_m.symm ▸ hst.arena_refs, hrp_m.symm ▸ hst.repr_inv, hgu_m.symm ▸ hst.glue_used23_eq⟩

public theorem cg_coreState_of_sub_cong {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sub : List ArrayFieldTag} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hlen_sub : ArrLensOk h' sub vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (hgu' : .glue_used ∈ sub → vs'.glue_used[23]? = vs.glue_used[23]?)
    (h_vals : .values ∈ sub) (h_lvl : .level ∈ sub) (h_rsn : .reason ∈ sub)
    (h_trl : .trail ∈ sub) (h_tp : .trail_pos ∈ sub) (h_ar : .arena ∈ sub)
    (h_wv : .watch_vec ∈ sub) (h_ws : .watch_stk ∈ sub) (h_rp : .repr ∈ sub)
    (h_ft : .frame_trail ∈ sub) :
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 (cgOverlay sub vs' vs) := by
  let vs_m := cgOverlay sub vs' vs
  have heq : ∀ a ∈ sub, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have har_m : vs_m.arena = vs'.arena := heq .arena h_ar
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound (heq .values h_vals) (heq .level h_lvl)
    (heq .reason h_rsn) (heq .trail h_trl) (heq .trail_pos h_tp) (heq .frame_trail h_ft)
    har_m (heq .watch_vec h_wv) (heq .watch_stk h_ws)
  have hrp_m : vs_m.repr = vs'.repr := heq .repr h_rp
  have hgu_m : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    by_cases hmem : .glue_used ∈ sub
    · have h1 : vs_m.glue_used = vs'.glue_used := heq .glue_used hmem
      rw [h1, hgu' hmem]; exact hst.glue_used23_eq
    · have h1 : vs_m.glue_used = vs.glue_used := cgOverlay_not_mem (sub := sub) hmem
      rw [h1]; exact hst.glue_used23_eq
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_sub hst.arr_lens, hcore_m, hst.hdr.trans hhdr,
    (har_m.symm ▸ hrefs').trans hst.arena_refs, hrp_m.symm ▸ hrepr', hgu_m⟩

public theorem cg_coreState_markGarb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_len : cref < vs.arena.length) (ag' : BitVec 64) :
    let h' := h.set_arena_garbage ag'
    let vs' := vs.set .arena (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32))
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have halen_le : h.arena_len.toNat ≤ vs.arena.length := har_len.symm ▸ hst.core.bounds.arena_len_le
  obtain ⟨hrefs_mg, har_inv', hnd_fn, _, _⟩ :=
    arenaClausesInv_markGarb halen_le hst.core.witness.arena href
  have hhdr_eq : arenaHdr vs.arena cref = vs.arena[cref]'hcr_len := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_len]; rfl
  have har'_eq : vs'.arena = vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32) := by
    dsimp only [vs']; rw [hhdr_eq]; rfl
  have hrefs_eq : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := har'_eq.symm ▸ hrefs_mg
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk :=
    har'_eq.symm ▸ modeWatchesInv_with_refs hst.core.witness.watches (fun _ hr => hrefs_mg ▸ hr)
  have hlen' : ArrLensOk h' congAllArrs vs' := by
    have h1 := cg_arrLensOk_set hst.arr_lens (a := .arena)
      (List.length_set.trans har_len :
        (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32)).length =
          expectedArrLen h .arena)
    exact fun a ha => expectedArrLen_congr_hdr hhdr.cfg a ▸ h1 a ha
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have h1 := hst.core.witness.lvl_le i hi
    rw [hst.core.cur_level_zero] at h1; exact Nat.le_zero.mp h1
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena :=
    har'_eq.symm ▸ arenaLargeSrchOk_markGarb halen_le hst.core.witness.arena href
      hst.core.witness.srch_ok
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { hst.core.witness with
      arena := har'_eq.symm ▸ har_inv'
      watches := hwt'
      reason_inv := fun idx hi hne => absurd (hst.core.witness.vals_level0_rsn_none _
        (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
        (hzero idx hi)) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hst.core.witness.vals_level0_rsn_none _
        (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
        (hzero idx hi)) hne
      srch_ok := hsrch' }
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl,
      cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', har'_eq.symm ▸ hnd_fn hst.core.nodup,
      by
        unfold FirstReducibleOk
        rw [show h'.first_reducible = h.first_reducible from rfl, hrefs_eq]
        exact hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs_eq.trans hst.arena_refs, hst.repr_inv,
    hst.glue_used23_eq⟩

public theorem cg_coreState_of_pushWatch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {lit w0 w1 : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hwb' : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hlen_wp : ArrLensOk (pushWatchHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hoth : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * h.cur_vars.toNat ∧
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 2 ∧
      (∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? =
          vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)
    (hno : ok = false → lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
      ∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hocc : (w0 &&& 0x80000000#32) = 0#32 ∧ w1.toNat < 0x80000000 ∧
      w1.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ 3 ≤ w0.toNat) :
    let h' := pushWatchHdr h wlen' wu'
    let vs_wp := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay watchPushArrs vs_wp vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs_wp vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq_wp : ∀ a ∈ watchPushArrs, vs' a = vs_wp a := fun a ha => cgOverlay_mem ha
  have hne_wp : ∀ a ∉ watchPushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have hwv' : vs'.watch_vec = wvec' := heq_wp .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq_wp .watch_stk (by decide)
  have har' : vs'.arena = vs.arena := hne_wp .arena (by decide)
  have hmw' := cg_modeWatchesInv_of_pushWatch (h := h) (h' := h') (vs := vs) (vs' := vs')
    (ar := vs.arena) (lit := lit) (w0 := w0) (w1 := w1) (cnt := 2#32) (ok := ok)
    rfl rfl rfl hst.core.witness.watches (by rw [hwv', hws']; exact hlay')
    (by rw [hwv', hws']; exact hoth)
    (fun ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok ht
      rw [hwv', hws']; exact ⟨h1, Or.inr rfl, h2, h3, h4, fun _ => h5⟩)
    (fun hf hl => by rw [hwv', hws']; exact hno hf hl)
    (fun _ h1 => by cases h1) (fun _ _ => ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun _ => hocc.2.2.2⟩)
  have hrp_e : vs'.repr = vs.repr := hne_wp .repr (by decide)
  have hgu_e : vs'.glue_used = vs.glue_used := hne_wp .glue_used (by decide)
  have hw' := cg_witness_congr_watches (h' := h') hst.core.witness rfl rfl rfl rfl rfl
    (hne_wp .values (by decide)) (hne_wp .level (by decide)) (hne_wp .reason (by decide))
    (hne_wp .trail (by decide)) (hne_wp .trail_pos (by decide)) (hne_wp .frame_trail (by decide))
    har' (har'.symm ▸ hmw')
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    ⟨⟨hwb'.max_vars_lt, hst.core.bounds.arena_cap_lt, hwb'.wcap_lt, hwb'.cur_vars_le,
      hst.core.bounds.arena_len_le, hwb'.wlen_le, hst.core.bounds.trail_end_le,
      hst.core.bounds.propagated_le⟩,
      cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw',
      har'.symm ▸ hst.core.nodup, har'.symm ▸ hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_wp hst.arr_lens, hcore'', hst.hdr.trans hhdr,
    har'.symm ▸ hst.arena_refs, hrp_e.symm ▸ hst.repr_inv, hgu_e.symm ▸ hst.glue_used23_eq⟩

private theorem cg_watch_out {cv wlen l lit idx : Nat} {wv wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wv wstk) (hl : l < 2 * cv) (hlit : lit < 2 * cv)
    (hne : l ≠ lit) (hidx : idx < watchSize wv l)
    (hout : ∀ i, i < watchOff wv lit ∨ watchOff wv lit + watchSize wv lit ≤ i →
      wstk'[i]? = wstk[i]?) :
    wstk'[watchOff wv l + idx]? = wstk[watchOff wv l + idx]? := by
  by_cases hsz0 : watchSize wv lit = 0
  · by_cases hlt : watchOff wv l + idx < watchOff wv lit
    · exact hout _ (Or.inl hlt)
    · exact hout _ (Or.inr (by rw [hsz0, Nat.add_zero]; exact Nat.le_of_not_lt hlt))
  · rcases hlay.disjoint l lit hl hlit hne (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)
        (Nat.pos_of_ne_zero hsz0) with ha | hb
    · exact hout _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) ha))
    · exact hout _ (Or.inr (Nat.le_trans hb (Nat.le_add_right _ _)))

public theorem cg_coreState_shrink_slice {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {lit new_sz : Nat} (hlit : lit < 2 * h.cur_vars.toNat)
    (hle : new_sz ≤ watchSize vs.watch_vec lit)
    {wstk' : List (BitVec 32)} (hwl' : wstk'.length = h.wcap.toNat) (wu' : BitVec 64)
    (hout : ∀ idx, idx < watchOff vs.watch_vec lit ∨
      watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hslice : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' lit
      (watchOff vs.watch_vec lit) new_sz) :
    let h' := h.set_wusable wu'
    let vs' := (vs.set .watch_vec (vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz))).set
      .watch_stk wstk'
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hwv1 : 2 * lit + 1 < vs.watch_vec.length :=
    hwv_len.symm ▸ cg_2x_add1_lt (Nat.lt_of_lt_of_le hlit
      (Nat.mul_le_mul_left 2 hst.core.bounds.cur_vars_le))
  have hsz_lt : new_sz < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hle (vs.watch_vec[2 * lit + 1]?.getD 0#32).isLt
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; rw [ite_eq_right hst.core.dense_nonzero] at hw; exact hw
  have hlay := hdw.layout
  let wvec' := vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz)
  have hoff_eq : ∀ l, watchOff wvec' l = watchOff vs.watch_vec l := fun l => by
    unfold watchOff wvec'; rw [List.getElem?_set_ne (cg_odd_ne_even lit l)]
  have hsz_self : watchSize wvec' lit = new_sz := by
    unfold watchSize wvec'
    rw [List.getElem?_set_self hwv1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hsz_ne : ∀ l, l ≠ lit → watchSize wvec' l = watchSize vs.watch_vec l := fun l hne => by
    unfold watchSize wvec'; rw [List.getElem?_set_ne (cg_2x1_ne_of_ne hne)]
  have hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; by_cases e : l = lit
      · subst l; rw [hoff_eq, hsz_self]
        exact Nat.le_trans (Nat.add_le_add_left hle _) (hlay.bounds lit hlit)
      · rw [hoff_eq, hsz_ne l e]; exact hlay.bounds l hl
    · intro l hl hpos; by_cases e : l = lit
      · subst l; rw [hoff_eq]; rw [hsz_self] at hpos
        exact hlay.pos_off lit hlit (Nat.lt_of_lt_of_le hpos hle)
      · rw [hoff_eq]; rw [hsz_ne l e] at hpos; exact hlay.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2; rw [hoff_eq, hoff_eq]
      by_cases e1 : l1 = lit
      · subst l1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne l2 (Ne.symm hne)] at hp2 ⊢
        rcases hlay.disjoint lit l2 h1 h2 hne (Nat.lt_of_lt_of_le hp1 hle) hp2 with ha | hb
        · exact Or.inl (Nat.le_trans (Nat.add_le_add_left hle _) ha)
        · exact Or.inr hb
      · rw [hsz_ne l1 e1] at hp1 ⊢
        by_cases e2 : l2 = lit
        · subst l2; rw [hsz_self] at hp2 ⊢
          rcases hlay.disjoint l1 lit h1 h2 hne hp1 (Nat.lt_of_lt_of_le hp2 hle) with ha | hb
          · exact Or.inl ha
          · exact Or.inr (Nat.le_trans (Nat.add_le_add_left hle _) hb)
        · rw [hsz_ne l2 e2] at hp2 ⊢; exact hlay.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx; rw [hoff_eq]
      by_cases e : l = lit
      · subst l; rw [hsz_self] at hidx
        have hns : ∀ {p rem}, DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
            vs.arena wstk' lit p rem → ∀ {j}, j < rem → wstk'[p + j]? ≠ some 0xFFFFFFFF#32 := by
          intro p rem hs; induction hs with
          | empty => intro _ hj; exact False.elim (Nat.not_lt_zero _ hj)
          | bin hp _ hne _ _ _ ih =>
            intro j hj; cases j with
            | zero =>
              intro hs; rw [Nat.add_zero, hp] at hs; exact hne (Option.some.inj hs)
            | succ k =>
              have h1 := ih (Nat.lt_of_succ_lt_succ hj)
              rwa [Nat.add_assoc, Nat.add_comm 1 k] at h1
          | occ hp1 hp2 hf _ hlt _ _ ih =>
            intro j hj; cases j with
            | zero =>
              intro hs; rw [Nat.add_zero, hp1] at hs; cases hs; revert hf; decide
            | succ k =>
              cases k with
              | zero =>
                intro hs; rw [hp2] at hs; cases hs; revert hlt; decide
              | succ m =>
                have h1 := ih (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))
                rwa [Nat.add_assoc, Nat.add_comm 2 m] at h1
        exact hns hslice hidx
      · rw [hsz_ne l e] at hidx
        rw [cg_watch_out hlay hl hlit e hidx hout]; exact hlay.no_sentinel l hl idx hidx
  have hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena wvec' wstk' :=
    ⟨hlay', fun l hl => by
      by_cases e : l = lit
      · subst l; rw [hoff_eq, hsz_self]; exact hslice
      · rw [hoff_eq, hsz_ne l e]
        exact Dense.denseWatchSliceOk_relocate
          (fun idx hidx => cg_watch_out hlay hl hlit e hidx hout) (hdw.slices l hl)⟩
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena wvec' wstk'
    unfold ModeWatchesInv; rw [ite_eq_right hst.core.dense_nonzero]; exact hdw'
  have hlen' : ArrLensOk h' congAllArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]
    by_cases hwv : a = .watch_vec
    · subst hwv; exact List.length_set.trans hwv_len
    · by_cases hws : a = .watch_stk
      · subst hws; exact hwl'
      · change (vs' a).length = expectedArrLen h a
        rw [ArrVals.get_set_ne _ hws wstk', ArrVals.get_set_ne _ hwv wvec']
        exact hst.arr_lens a ha
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl,
      cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg,
      { hst.core.witness with watches := hwt' }, hst.core.nodup,
      hst.core.first_red_ok, hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

public theorem cg_coreState_of_defrag {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hwb' : WatchHdrBounds (defragHdr h wlen'))
    (hlen_df : ArrLensOk (defragHdr h wlen') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hall : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    let h' := defragHdr h wlen'
    let vs_df := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay watchPushArrs vs_df vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs_df vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq_df : ∀ a ∈ watchPushArrs, vs' a = vs_df a := fun a ha => cgOverlay_mem ha
  have hne_df : ∀ a ∉ watchPushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have hwv' : vs'.watch_vec = wvec' := heq_df .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq_df .watch_stk (by decide)
  have har' : vs'.arena = vs.arena := hne_df .arena (by decide)
  have hmw' := cg_modeWatchesInv_of_defrag (h := h) (h' := h') (vs := vs) (vs' := vs')
    (ar := vs.arena) rfl rfl rfl hst.core.witness.watches (by rw [hwv', hws']; exact hlay')
    (by rw [hwv', hws']; exact hall)
  have hrp_e : vs'.repr = vs.repr := hne_df .repr (by decide)
  have hgu_e : vs'.glue_used = vs.glue_used := hne_df .glue_used (by decide)
  have hw' := cg_witness_congr_watches (h' := h') hst.core.witness rfl rfl rfl rfl rfl
    (hne_df .values (by decide)) (hne_df .level (by decide)) (hne_df .reason (by decide))
    (hne_df .trail (by decide)) (hne_df .trail_pos (by decide)) (hne_df .frame_trail (by decide))
    har' (har'.symm ▸ hmw')
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    ⟨⟨hwb'.max_vars_lt, hst.core.bounds.arena_cap_lt, hwb'.wcap_lt, hwb'.cur_vars_le,
      hst.core.bounds.arena_len_le, hwb'.wlen_le, hst.core.bounds.trail_end_le,
      hst.core.bounds.propagated_le⟩,
      cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw',
      har'.symm ▸ hst.core.nodup, har'.symm ▸ hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_df hst.arr_lens, hcore'', hst.hdr.trans hhdr,
    har'.symm ▸ hst.arena_refs, hrp_e.symm ▸ hst.repr_inv, hgu_e.symm ▸ hst.glue_used23_eq⟩

/-! ## 2b. V2 Bin-Rebuild, Flush-Binary-Watches & Worklist Preservation Helpers -/

private theorem cg_arenaSkipShrk_prefix {ar ar' : List (BitVec 32)} {alen p fuel : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaSkipShrk ar' alen p fuel = arenaSkipShrk ar alen p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ _ ih =>
    unfold arenaSkipShrk
    by_cases hp : p < alen
    · rw [ite_eq_left hp, ite_eq_left hp, hpre p hp]
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne, ite_eq_left hne]; exact ih
      · rw [ite_eq_right hne, ite_eq_right hne]
    · rw [ite_eq_right hp, ite_eq_right hp]

private theorem cg_arenaNextOff_prefix {ar ar' : List (BitVec 32)} {alen cref : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaNextOff ar' alen cref = arenaNextOff ar alen cref := by
  unfold arenaNextOff
  by_cases h3 : cref + 3 > alen
  · rw [ite_eq_left h3, ite_eq_left h3]
  · have h3le : cref + 3 ≤ alen := Nat.le_of_not_lt h3
    rw [ite_eq_right h3, ite_eq_right h3,
      hpre cref (cg_lt_add3_of_le (k := 0) (by decide) h3le),
      hpre (cref + 2) (cg_lt_add3_of_le (k := 2) (by decide) h3le)]
    by_cases hp : cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
      by_cases hsh : (ar[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
      · rw [ite_eq_left hsh, ite_eq_left hsh]; exact cg_arenaSkipShrk_prefix hpre
      · rw [ite_eq_right hsh, ite_eq_right hsh]

private theorem cg_arenaScanRefs_prefix {ar ar' : List (BitVec 32)} {alen pos fuel : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaScanRefs ar' alen pos fuel = arenaScanRefs ar alen pos fuel := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ _ ih =>
    unfold arenaScanRefs
    by_cases h3 : pos + 3 ≤ alen
    · rw [ite_eq_left h3, ite_eq_left h3, cg_arenaNextOff_prefix hpre]; exact congrArg (pos :: ·) ih
    · rw [ite_eq_right h3, ite_eq_right h3]

private theorem cg_arenaClauseRefs_prefix {ar ar' : List (BitVec 32)} {alen : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaClauseRefs ar' alen = arenaClauseRefs ar alen :=
  cg_arenaScanRefs_prefix hpre

private theorem cg_arenaClauseLits_prefix {ar ar' : List (BitVec 32)} {alen r : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?)
    (hfit : r + 3 + arenaClauseSize ar r ≤ alen) :
    arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
    unfold arenaClauseSize; rw [hpre (r + 2) (cg_add2_lt_of_add3_le hfit)]
  unfold arenaClauseLits; rw [hsz]; congr 1; apply List.ext_getElem?; intro k
  by_cases hk : k < arenaClauseSize ar r
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
      List.getElem?_drop]
    exact hpre (r + 3 + k) (cg_add_lt_of_add3_le hk hfit)
  · have hge := Nat.le_of_not_lt hk
    rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hge),
      List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hge)]

private theorem cg_arenaClausesInv_prefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar)
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    ArenaClausesInv F_cur cv alen ar' := by
  have hrefs := cg_arenaClauseRefs_prefix hpre
  refine ⟨hinv.len_ok, ?_, ?_, ?_, ?_⟩
  · intro r hr; rw [hrefs] at hr; have hw := hinv.refs_wf r hr
    have hfit := Nat.le_trans hw.2.2.1 hw.2.2.2.1
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hpre (r + 2) (cg_add2_lt_of_add3_le hfit)]
    rw [hsz, cg_arenaNextOff_prefix hpre]; exact hw
  · intro r hr hsh; rw [hrefs] at hr; have hw := hinv.refs_wf r hr
    have hfit := Nat.le_trans hw.2.2.1 hw.2.2.2.1
    have hhd : arenaHdr ar' r = arenaHdr ar r := by
      unfold arenaHdr; rw [hpre r (cg_lt_of_add3_le hfit)]
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hpre (r + 2) (cg_add2_lt_of_add3_le hfit)]
    obtain ⟨t, ht1, ht2, ht3⟩ := hinv.shrk_term r hr (hhd ▸ hsh)
    exact ⟨t, hsz ▸ ht1, ht2, (hpre t ht2).trans ht3⟩
  · intro r hr hng; rw [hrefs] at hr; have hw := hinv.refs_wf r hr
    have hfit := Nat.le_trans hw.2.2.1 hw.2.2.2.1
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hpre r (cg_lt_of_add3_le hfit)]
    rw [cg_arenaClauseLits_prefix hpre hfit]; exact hinv.lits_lt r hr (hgb ▸ hng)
  · intro r hr hng; rw [hrefs] at hr; have hw := hinv.refs_wf r hr
    have hfit := Nat.le_trans hw.2.2.1 hw.2.2.2.1
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hpre r (cg_lt_of_add3_le hfit)]
    rw [cg_arenaClauseLits_prefix hpre hfit]; exact hinv.entails r hr (hgb ▸ hng)

private theorem cg_arenaVarsNodup_prefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar)
    (hnd : ArenaVarsNodup alen ar) (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [cg_arenaClauseRefs_prefix hpre] at hr; have hw := hinv.refs_wf r hr
  have hfit := Nat.le_trans hw.2.2.1 hw.2.2.2.1
  have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
    unfold arenaClauseGarb arenaHdr; rw [hpre r (cg_lt_of_add3_le hfit)]
  rw [cg_arenaClauseLits_prefix hpre hfit]; exact hnd r hr (hgb ▸ hng)

private theorem cg_arenaLargeSrchOk_prefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := fun r hr hng => by
  rw [cg_arenaClauseRefs_prefix hpre] at hr; have hw := hinv.refs_wf r hr
  have hfit := Nat.le_trans hw.2.2.1 hw.2.2.2.1
  rw [hpre r (cg_lt_of_add3_le hfit)] at hng
  rw [hpre (r + 1) (cg_add1_lt_of_add3_le hfit), hpre (r + 2) (cg_add2_lt_of_add3_le hfit)]
  exact hsrch r hr hng

public theorem cg_coreState_of_saveBins {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {nb_bin' oom' : BitVec 64} {wv' : List (BitVec 32)} {lm' : List (BitVec 8)}
    {b : ArrayFieldTag} {bs : List (BitVec 32)}
    (hb_mem : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag))
    (hb_ty : Val b.elemTy = BitVec 32)
    (hb_len : bs.length = expectedArrLen h b)
    (har_pre : b = .arena → ∀ idx < h.arena_len.toNat, bs[idx]? = vs.arena[idx]?)
    (hlen_scb : ArrLensOk
      ((((h.set_wlen (if 0 < h.wcap.toNat then 1#64 else 0#64)).set_wusable 0#64).set_num_binary
        nb_bin').set_oom oom') congSaveClearBinsArrs ((vs.set .watch_vec wv').set .lit_mark lm'))
    (hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
      (if 0 < h.wcap.toNat then 1#64 else 0#64).toNat h.dense_mode vs.arena wv' vs.watch_stk) :
    let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
    let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
    let vs1 := (vs.set .watch_vec wv').set .lit_mark lm'
    let vs' := vs1.set b (hb_ty ▸ bs)
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro wlen' h' vs1 vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwlen_le : wlen'.toNat ≤ h.wcap.toNat := by
    dsimp only [wlen']; by_cases hc : 0 < h.wcap.toNat
    · rw [ite_eq_left hc]; exact hc
    · rw [ite_eq_right hc]; exact Nat.zero_le _
  have hlen1 : ArrLensOk h' congAllArrs vs1 := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]
    by_cases hlm : a = .lit_mark
    · subst hlm; exact hlen_scb .lit_mark (by decide)
    · by_cases hwv : a = .watch_vec
      · subst hwv; exact hlen_scb .watch_vec (by decide)
      · have h1 : vs1.get a = vs.get a :=
          (ArrVals.get_set_ne (vs.set .watch_vec wv') hlm lm').trans
            (ArrVals.get_set_ne vs hwv wv')
        change (vs1.get a).length = expectedArrLen h a; rw [h1]; exact hst.arr_lens a ha
  have hlen' : ArrLensOk h' congAllArrs vs' := by
    have hxs_len : (hb_ty ▸ bs : List (Val b.elemTy)).length = expectedArrLen h' b := by
      have hlen_cast : ∀ {α β : Type} (heq : α = β) (l : List β),
          (heq ▸ l : List α).length = l.length := fun heq _ => by cases heq; rfl
      rw [hlen_cast hb_ty bs, expectedArrLen_congr_hdr hhdr.cfg b]; exact hb_len
    exact cg_arrLensOk_set hlen1 (a := b) hxs_len
  have hne_core : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_vec, .watch_stk, .repr, .glue_used] : List ArrayFieldTag), a ≠ b := by
    intro a ha he; subst he
    rcases List.mem_cons.mp hb_mem with rfl | hb2
    · revert ha; decide
    · rcases List.mem_cons.mp hb2 with rfl | hb3
      · revert ha; decide
      · rcases List.mem_cons.mp hb3 with rfl | hb4
        · revert ha; decide
        · cases hb4
  have hget_ne : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_stk, .repr, .glue_used] : List ArrayFieldTag), vs' a = vs a := fun a ha =>
    (ArrVals.get_set_ne _ (hne_core a (by revert ha; cases a <;> decide)) _).trans
      ((ArrVals.get_set_ne _ (by revert ha; cases a <;> decide) _).trans
        (ArrVals.get_set_ne _ (by revert ha; cases a <;> decide) _))
  have hwv_eq : vs'.watch_vec = wv' :=
    (ArrVals.get_set_ne vs1 (hne_core .watch_vec (by decide)) (hb_ty ▸ bs)).trans
      ((ArrVals.get_set_ne (a := .lit_mark) (b := .watch_vec) _ (by decide) lm').trans
        (ArrVals.get_set_self vs .watch_vec wv'))
  have hws_eq : vs'.watch_stk = vs.watch_stk := hget_ne .watch_stk (by decide)
  have har_pre' : ∀ idx < h.arena_len.toNat, vs'.arena[idx]? = vs.arena[idx]? := by
    by_cases hba : b = .arena
    · subst hba; have hty : hb_ty = rfl := Subsingleton.elim _ _; subst hty
      have he : vs'.arena = bs := ArrVals.get_set_self vs1 .arena bs
      rw [he]; exact har_pre rfl
    · have he : vs'.arena = vs.arena :=
        (ArrVals.get_set_ne _ (Ne.symm hba) _).trans
          ((ArrVals.get_set_ne _ (by decide : (.arena : ArrayFieldTag) ≠ .lit_mark) _).trans
            (ArrVals.get_set_ne _ (by decide : (.arena : ArrayFieldTag) ≠ .watch_vec) _))
      intro _ _; rw [he]
  have hrefs_eq := cg_arenaClauseRefs_prefix har_pre'
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl,
      show h'.wlen = wlen' from rfl, show h'.dense_mode = h.dense_mode from rfl, hwv_eq, hws_eq]
    exact modeWatchesInv_with_refs hmw' (fun _ hr => hrefs_eq ▸ hr)
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have h1 := hst.core.witness.lvl_le i hi
    rw [hst.core.cur_level_zero] at h1; exact Nat.le_zero.mp h1
  have htr_e : vs'.trail = vs.trail := hget_ne .trail (by decide)
  have hva_e : vs'.values = vs.values := hget_ne .values (by decide)
  have hlv_e : vs'.level = vs.level := hget_ne .level (by decide)
  have hrs_e : vs'.reason = vs.reason := hget_ne .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hget_ne .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hget_ne .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hget_ne .repr (by decide)
  have hgu_e : vs'.glue_used = vs.glue_used := hget_ne .glue_used (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := cg_arenaClausesInv_prefix hst.core.witness.arena har_pre'
      watches := hwt', cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := htr_e.symm ▸ hst.core.witness.trail_lits_lt
      trail_vars_nodup := htr_e.symm ▸ hst.core.witness.trail_vars_nodup
      vals_domain := hva_e.symm ▸ hst.core.witness.vals_domain
      vals_neg_iff := hva_e.symm ▸ hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva_e, htr_e]; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva_e, hlv_e, htr_e]; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva_e, hlv_e]; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv_e, htr_e, hrs_e]; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv_e, htr_e]; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva_e, hlv_e]; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp_e, htr_e]; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by
        rw [hva_e, hlv_e, hrs_e]; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := hft_e.symm ▸ hst.core.witness.frame_trail_lt
      frame_trail_mono := hft_e.symm ▸ hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft_e, hlv_e, htr_e]; exact hst.core.witness.frame_trail_before_lt
      reason_inv := fun idx hi => by
        dsimp only; rw [htr_e, hrs_e]; intro hne
        exact absurd (hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)) hne
      reason_lit_mem := fun idx hi => by
        dsimp only; rw [htr_e, hrs_e]; intro hne _
        exact absurd (hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)) hne
      srch_ok := cg_arenaLargeSrchOk_prefix hst.core.witness.arena
        hst.core.witness.srch_ok har_pre' }
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨{ hst.core.bounds with wlen_le := hwlen_le }, cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg,
      hw', cg_arenaVarsNodup_prefix hst.core.witness.arena hst.core.nodup har_pre',
      by change FirstReducibleOk h.arena_len.toNat h.first_reducible vs'.arena
         unfold FirstReducibleOk; rw [hrefs_eq]; exact hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs_eq.trans hst.arena_refs,
    hrp_e.symm ▸ hst.repr_inv, hgu_e.symm ▸ hst.glue_used23_eq⟩

public theorem cg_coreState_of_restoreBins {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hdb' : DenseHdrBounds h')
    (hlen_rb : ArrLensOk h' (congRestoreBinsArrs ++ [.wsort]) vs')
    (hcl0' : h'.cur_level = 0#64) (hdm' : h'.dense_mode = h.dense_mode)
    (hfr' : h'.first_reducible = h.first_reducible)
    (htr' : ClauseTrailOk F0 F_cur h' vs')
    (hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs.arena vs'.watch_vec vs'.watch_stk) :
    let vs_m := cgOverlay (congRestoreBinsArrs ++ [.wsort]) vs' vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs_m := by
  intro vs_m
  have heq : ∀ a ∈ congRestoreBinsArrs ++ [.wsort], vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ congRestoreBinsArrs ++ [.wsort], vs_m a = vs a :=
    fun a ha => cgOverlay_not_mem ha
  have har_m : vs_m.arena = vs.arena := hne .arena (by decide)
  have hval_m : vs_m.values = vs'.values := heq .values (by decide)
  have hlvl_m : vs_m.level = vs'.level := heq .level (by decide)
  have hrsn_m : vs_m.reason = vs'.reason := heq .reason (by decide)
  have htrl_m : vs_m.trail = vs'.trail := heq .trail (by decide)
  have htp_m : vs_m.trail_pos = vs'.trail_pos := heq .trail_pos (by decide)
  have hft_m : vs_m.frame_trail = vs'.frame_trail := heq .frame_trail (by decide)
  have hwv_m : vs_m.watch_vec = vs'.watch_vec := heq .watch_vec (by decide)
  have hws_m : vs_m.watch_stk = vs'.watch_stk := heq .watch_stk (by decide)
  have hrp_m : vs_m.repr = vs.repr := hne .repr (by decide)
  have hgu_m : vs_m.glue_used = vs.glue_used := hne .glue_used (by decide)
  have htr_m : ClauseTrailOk F0 F_cur h' vs_m :=
    { ext_sound := htr'.ext_sound, inconsistent_sound := htr'.inconsistent_sound
      cur_level_le := htr'.cur_level_le
      trail_lits_lt := htrl_m.symm ▸ htr'.trail_lits_lt
      trail_vars_nodup := htrl_m.symm ▸ htr'.trail_vars_nodup
      vals_domain := hval_m.symm ▸ htr'.vals_domain
      vals_neg_iff := hval_m.symm ▸ htr'.vals_neg_iff
      trail_vals_true := by rw [hval_m, htrl_m]; exact htr'.trail_vals_true
      vals_pos_on_trail := by rw [hval_m, hlvl_m, htrl_m]; exact htr'.vals_pos_on_trail
      vals_lvl_le := by rw [hval_m, hlvl_m]; exact htr'.vals_lvl_le
      dec_earliest := by rw [hlvl_m, htrl_m, hrsn_m]; exact htr'.dec_earliest
      levels_inhabited := by rw [hlvl_m, htrl_m]; exact htr'.levels_inhabited
      vals_level0_sound := by rw [hval_m, hlvl_m]; exact htr'.vals_level0_sound
      trail_pos_inv := by rw [htp_m, htrl_m]; exact htr'.trail_pos_inv
      vals_level0_rsn_none := by rw [hval_m, hlvl_m, hrsn_m]; exact htr'.vals_level0_rsn_none
      frame_trail_lt := hft_m.symm ▸ htr'.frame_trail_lt
      frame_trail_mono := hft_m.symm ▸ htr'.frame_trail_mono
      frame_trail_before_lt := by rw [hft_m, hlvl_m, htrl_m]; exact htr'.frame_trail_before_lt }
  have har_inv : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs_m.arena := by
    rw [hhdr.cur_vars, hhdr.arena_len, har_m]; exact hst.core.witness.arena
  have hwt_m : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_m.arena vs_m.watch_vec vs_m.watch_stk := by
    rw [har_m, hwv_m, hws_m]; exact hmw'
  have hsrch_m : arenaLargeSrchOk (arenaClauseRefs vs_m.arena h'.arena_len.toNat) vs_m.arena := by
    rw [hhdr.arena_len, har_m]; exact hst.core.witness.srch_ok
  have hcore_m : CongDenseCore F0 F_cur h' vs_m :=
    ⟨hdb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg,
      Proofs.Forward.coreWitnessInv_of_clauseTrailOk_lvl0 htr_m hcl0' har_inv hwt_m hsrch_m,
      by rw [hhdr.arena_len, har_m]; exact hst.core.nodup,
      by rw [hhdr.arena_len, hfr', har_m]; exact hst.core.first_red_ok,
      hcl0', hdm' ▸ hst.core.dense_nonzero⟩
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_rb hst.arr_lens, hcore_m, hst.hdr.trans hhdr,
    by rw [hhdr.arena_len, har_m]; exact hst.arena_refs,
    by rw [hhdr.cur_vars, hrp_m]; exact hst.repr_inv, hgu_m.symm ▸ hst.glue_used23_eq⟩

private theorem cg_binOnlySlice_to_dense {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    DenseWatchSliceOk F_cur cv alen ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih

public theorem cg_coreState_of_flushBins {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {fl' wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' nb' : BitVec 64}
    (hwb' : WatchHdrBounds (collectFlushHdr h wlen' wu' nb'))
    (hlen_fb : ArrLensOk (collectFlushHdr h wlen' wu' nb') collectFlushArrs
      ((((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hbo' : BinOnlyWatchesInv F_cur (collectFlushHdr h wlen' wu' nb').cur_vars.toNat
      (collectFlushHdr h wlen' wu' nb').wlen.toNat wvec' wstk') :
    let h' := collectFlushHdr h wlen' wu' nb'
    let vs_fb := (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay collectFlushArrs vs_fb vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs_fb vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq : ∀ a ∈ collectFlushArrs, vs' a = vs_fb a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ collectFlushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have har' : vs'.arena = vs.arena := hne .arena (by decide)
  have hwv' : vs'.watch_vec = wvec' := heq .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq .watch_stk (by decide)
  have hrp' : vs'.repr = vs.repr := hne .repr (by decide)
  have hgu' : vs'.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [hwv', hws']
    change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs'.arena wvec' wstk'
    unfold ModeWatchesInv; rw [ite_eq_right hst.core.dense_nonzero]
    exact ⟨hbo'.layout, fun l hl => cg_binOnlySlice_to_dense (hbo'.slices l hl)⟩
  have hw' := cg_witness_congr_watches (h' := h') hst.core.witness rfl rfl rfl rfl rfl
    (heq .values (by decide)) (heq .level (by decide)) (hne .reason (by decide))
    (hne .trail (by decide)) (hne .trail_pos (by decide)) (hne .frame_trail (by decide))
    har' hmw'
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    ⟨⟨hwb'.max_vars_lt, hst.core.bounds.arena_cap_lt, hwb'.wcap_lt, hwb'.cur_vars_le,
      hst.core.bounds.arena_len_le, hwb'.wlen_le, hst.core.bounds.trail_end_le,
      hst.core.bounds.propagated_le⟩,
      cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw',
      har'.symm ▸ hst.core.nodup, har'.symm ▸ hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨cgOverlay_arrLensOk hhdr.cfg hlen_fb hst.arr_lens, hcore'', hst.hdr.trans hhdr,
    har'.symm ▸ hst.arena_refs, hrp'.symm ▸ hst.repr_inv, hgu'.symm ▸ hst.glue_used23_eq⟩

private theorem cg_occNext_frame {g_len occ_end : Nat} {scr scr' : List (BitVec 32)}
    (hpre : ∀ idx, g_len ≤ idx → idx < occ_end → scr'[idx]? = scr[idx]?) :
    ∀ {cur : BitVec 32} {cs : List Nat},
      (∀ u ∈ cs, CongOccNodeOff g_len occ_end u) →
      CongOccNext scr cur cs → CongOccNext scr' cur cs := by
  intro cur cs hnds hnx
  induction cs generalizing cur with
  | nil => exact hnx
  | cons u _ ih =>
    obtain ⟨heq, hrest⟩ := hnx; have hu := hnds u (List.mem_cons_self ..)
    refine ⟨heq, ih (fun v hv => hnds v (List.mem_cons_of_mem u hv)) ?_⟩
    rw [hpre (u + 2) (Nat.le_trans hu.1 (Nat.le_add_right u 2)) hu.2.1]; exact hrest

public theorem cg_wl_after_findUnits {F_cur : List (List Nat)} {h h' : FullHdr}
    {scr scr' : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hcap : h.scratch_cap.toNat < dimacsBound)
    (hseq : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr g_len 0)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hht : CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr scr g_len ht_off ht_sz)
    (hocc : ∃ occ_end, CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hqctx' : CongQueueCtx h' scr' g_len ctrl_off ht_off ht_sz)
    (hkeep : ∀ idx, idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat scr' g_len 0 ∧
      CongCtrlLayout h' scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat scr' scr' g_len ht_off ht_sz ∧
      ∃ occ_end, CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
  obtain ⟨hpos, hlt, _, hgl, _, hc0, hc1, hc2, hc3, _, _, hc9, _, hom, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩ := hlay
  have hsc_e : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hsc32 : h.scratch_cap.toNat < 2 ^ 32 := cg_lt_pow32_of_dimacs hcap
  have hq_le_inq : q_off ≤ inq_off := Nat.le_trans (Nat.le_add_right _ _) hqi
  have hqob_le_tail : q_off + occ_bkt ≤ tail_off :=
    Nat.le_trans hqi (Nat.le_trans (Nat.le_add_right _ _) hit)
  have hctrl5_lt_q : ctrl_off + 5 < q_off :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 < 12) ctrl_off) hcq
  have hkeep_lo : ∀ idx, idx ≠ ctrl_off + 5 → idx < q_off → scr'[idx]? = scr[idx]? :=
    fun idx hne hltq => hkeep idx hne (fun ⟨h1, _⟩ => Nat.not_lt_of_ge h1 hltq)
      (fun ⟨h1, _⟩ => Nat.not_lt_of_ge h1 (Nat.lt_of_lt_of_le hltq hq_le_inq))
  have hkeep_hi : ∀ idx, tail_off ≤ idx → scr'[idx]? = scr[idx]? := fun idx hge =>
    hkeep idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le hctrl5_lt_q
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hqob_le_tail) hge)))
      (fun ⟨_, h2⟩ => Nat.not_lt_of_ge (Nat.le_trans hqob_le_tail hge) h2)
      (fun ⟨_, h2⟩ => Nat.not_lt_of_ge (Nat.le_trans hit hge) h2)
  have hkeep_lt_ctrl : ∀ idx, idx < ctrl_off → scr'[idx]? = scr[idx]? := fun idx hi =>
    hkeep_lo idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
      (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) hcq))
  have hpre_gl : ∀ idx, idx < g_len → scr'[idx]? = scr[idx]? := fun idx hi =>
    hkeep_lt_ctrl idx (Nat.lt_of_lt_of_le hi hgl)
  have hseq' : CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat scr' g_len 0 :=
    hcv.symm ▸ congGateSeqOk_frame_slice (fun idx _ hi => hpre_gl idx hi) hseq
  have hlay' : CongCtrlLayout h' scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz := by
    rcases hqctx' with h0 | heq | ⟨ob', bo', to', io', qo', hl'⟩
    · exact absurd h0 (Nat.ne_of_gt hpos)
    · rw [hsc_e] at heq; exact absurd heq (Nat.ne_of_lt hlt)
    · have ⟨_, _, _, _, _, h0', h1', h2', h3', _, _, h9', _, hom', _, _, _, hqi', hit',
        htb', hbh', hhc', _, _, _⟩ := hl'
      rw [hsc_e] at hhc'
      have hkeep_eq : ∀ {k a b : Nat}, k ≠ 5 → k < 12 → a < 2 ^ 32 → b < 2 ^ 32 →
          scr[ctrl_off + k]?.getD 0#32 = BitVec.ofNat 32 a →
          scr'[ctrl_off + k]?.getD 0#32 = BitVec.ofNat 32 b → b = a := by
        intro k a b hk hk12 ha hb hae hbe
        rw [hkeep_lo (ctrl_off + k) (fun e => hk (Nat.add_left_cancel e))
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk12 ctrl_off) hcq), hae] at hbe
        have hnat := congrArg BitVec.toNat hbe
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb] at hnat
        exact hnat.symm
      have hlt_cap : ∀ {x}, x ≤ h.scratch_cap.toNat → x < 2 ^ 32 :=
        fun hx => Nat.lt_of_le_of_lt hx hsc32
      have hht_le : ht_off ≤ h.scratch_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hhc
      have hht_le' : ht_off ≤ h.scratch_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hhc'
      have hbo_le : bkt_off ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hbh) hht_le
      have hbo_le' : bo' ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hbh') hht_le'
      have hto_le : tail_off ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) htb) hbo_le
      have hto_le' : to' ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) htb') hbo_le'
      have hio_le : inq_off ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hit) hto_le
      have hio_le' : io' ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hit') hto_le'
      have hqo_le : q_off ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hqi) hio_le
      have hqo_le' : qo' ≤ h.scratch_cap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hqi') hio_le'
      have heq_ob : ob' = occ_bkt := hkeep_eq (k := 0) (by decide) (by decide)
        (Nat.lt_of_le_of_lt hom (by decide)) (Nat.lt_of_le_of_lt hom' (by decide)) hc0 h0'
      have heq_bo : bo' = bkt_off := hkeep_eq (k := 1) (by decide) (by decide)
        (hlt_cap hbo_le) (hlt_cap hbo_le') hc1 h1'
      have heq_io : io' = inq_off := hkeep_eq (k := 2) (by decide) (by decide)
        (hlt_cap hio_le) (hlt_cap hio_le') hc2 h2'
      have heq_qo : qo' = q_off := hkeep_eq (k := 3) (by decide) (by decide)
        (hlt_cap hqo_le) (hlt_cap hqo_le') hc3 h3'
      have heq_to : to' = tail_off := hkeep_eq (k := 9) (by decide) (by decide)
        (hlt_cap hto_le) (hlt_cap hto_le') hc9 h9'
      subst heq_ob heq_bo heq_io heq_qo heq_to; exact hl'
  have htail_le_bkt : tail_off ≤ bkt_off := Nat.le_trans (Nat.le_add_right _ _) htb
  have htail_le_ht : tail_off ≤ ht_off :=
    Nat.le_trans htail_le_bkt (Nat.le_trans (Nat.le_add_right _ _) hbh)
  have hht' : CongHtInv congAndArityMax F_cur h'.cur_vars.toNat scr' scr' g_len ht_off ht_sz := by
    rw [hcv]; intro k hk
    have hk_eq := hkeep_hi (ht_off + k) (Nat.le_trans htail_le_ht (Nat.le_add_right _ _))
    dsimp only; rw [hk_eq]
    rcases hht k hk with h1 | h2 | ⟨hg, hin⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_gl hg, congGateInSeq_frame hpre_gl hin⟩)
  obtain ⟨occ_end, hge_oe, hoe_le, hmod3, hnds, chains, hch, hdisj⟩ := hocc
  have hocc' : ∃ occ_end, CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
    refine ⟨occ_end, hge_oe, hoe_le, hmod3, ?_, chains, ?_, hdisj⟩
    · intro nd hnd
      have heq_nd := hkeep_lt_ctrl nd (Nat.lt_of_lt_of_le (Nat.lt_trans
        (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hnd.2.1) hoe_le)
      dsimp only; rw [heq_nd]
      exact ⟨(hnds nd hnd).1, congGateInSeq_frame hpre_gl (hnds nd hnd).2⟩
    · intro b hb
      obtain ⟨hbn, hbd, hnx, htl⟩ := hch b hb
      have hb_eq := hkeep_hi (bkt_off + b) (Nat.le_trans htail_le_bkt (Nat.le_add_right _ _))
      have ht_eq := hkeep_hi (tail_off + b) (Nat.le_add_right _ _)
      refine ⟨hbn, hbd, ?_, ht_eq.symm ▸ htl⟩
      rw [hb_eq]
      exact cg_occNext_frame
        (fun idx _ h2 => hkeep_lt_ctrl idx (Nat.lt_of_lt_of_le h2 hoe_le)) hbn hnx
  exact ⟨hseq', hlay', hht', hocc'⟩

/-! ## 3. Pure Arithmetic, Hash-Table & Queue Layout Helpers -/

public theorem cg_congReprInv_of_id (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) (hlen : nlits ≤ repr.length)
    (hid : ∀ l, l < nlits → (repr[l]?.getD 0#32).toNat = l) :
    CongReprInv F_cur nlits repr :=
  ⟨⟨hlen, fun l hl => by rw [hid l hl]; exact Nat.le_refl _⟩,
    fun l hl => by rw [hid l hl]; exact LitEquiv.refl _ _⟩

public theorem cg_bv64_sext_one : BitVec.signExtend 64 1#32 = 1#64 := by decide

public theorem cg_bv64_shl1_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  change (x <<< 1).toNat = 2 * x.toNat
  have h2 : x.toNat * 2 < 2 ^ 64 :=
    Nat.mul_comm x.toNat 2 ▸ Nat.mul_lt_mul_of_pos_left hx Nat.zero_lt_two
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt h2]
  exact Nat.mul_comm _ _

public theorem cg_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem cg_bv32_trunc_eq_ofNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx])

private theorem cg_pow2_le_8m {p : Nat} (hp : p ≤ 23) : 2 ^ p ≤ 8388608 :=
  Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hp) (by decide)

public theorem cg_ht_bkt_bound {g_len scr_cap v547 : Nat}
    (hscr : 256 ≤ scr_cap) (hgl_le : g_len ≤ 3 * scr_cap / 8)
    (hv_ge : 64 ≤ v547) (hv_top : v547 = 64 ∨ 2 * v547 ≤ scr_cap - g_len) :
    v547 + 56 ≤ scr_cap - g_len := by
  rcases hv_top with rfl | h2
  · have h8 : 8 * (120 + g_len) ≤ 8 * scr_cap := by
      have h1 : 8 * g_len ≤ 3 * scr_cap :=
        Nat.le_trans (Nat.mul_le_mul_left 8 hgl_le) (Nat.mul_div_le (3 * scr_cap) 8)
      have h2 : 8 * 120 ≤ 5 * scr_cap :=
        Nat.le_trans (by decide : 8 * 120 ≤ 5 * 256) (Nat.mul_le_mul_left 5 hscr)
      rw [Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add h2 h1) (by rw [← Nat.add_mul]; exact Nat.le_refl _)
    have hsum : 120 + g_len ≤ scr_cap := Nat.le_of_mul_le_mul_left h8 (by decide : 0 < 8)
    exact Nat.le_sub_of_add_le hsum
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide : 56 ≤ 64) hv_ge) v547)
      (Nat.two_mul v547 ▸ h2)

private theorem cg_ctrlLayout_mk {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz p : Nat}
    (hctrl_pos : 0 < ctrl_off)
    (hctrl_lt : ctrl_off < h.scratch_cap.toNat) (hctrl12 : ctrl_off + 12 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (h0 : scr[ctrl_off]? = some (BitVec.ofNat 32 occ_bkt))
    (h1 : scr[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt_off))
    (h2 : scr[ctrl_off + 2]? = some (BitVec.ofNat 32 inq_off))
    (h3 : scr[ctrl_off + 3]? = some (BitVec.ofNat 32 q_off))
    (h4 : scr[ctrl_off + 4]? = some 0#32) (h5 : scr[ctrl_off + 5]? = some 0#32)
    (h6 : scr[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off))
    (h7 : scr[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz))
    (h9 : scr[ctrl_off + 9]? = some (BitVec.ofNat 32 tail_off))
    (hp1 : 1 ≤ p) (hp22 : p ≤ 22) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off)
    (hinq_tail : inq_off + congInqWords h.cur_vars.toNat ≤ tail_off)
    (htail_bkt : tail_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat) :
    CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  have hocc_pos : 0 < occ_bkt := hocc.symm ▸ Nat.pow_pos Nat.zero_lt_two
  have hc12_cap : ctrl_off + 12 ≤ h.scratch_cap.toNat :=
    Nat.le_trans hctrl12 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hq_inq
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hinq_tail
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans htail_bkt
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hbkt_ht
            (Nat.le_trans (Nat.le_add_right _ _) hht_cap)))))))))
  refine ⟨hctrl_pos, hctrl_lt, hc12_cap, hgl_ctrl, hgl_max,
    by rw [h0]; rfl, by rw [h1]; rfl, by rw [h2]; rfl, by rw [h3]; rfl,
    by rw [h6]; rfl, by rw [h7]; rfl, by rw [h9]; rfl, hocc_pos, hocc_max,
    ⟨p, hp1, hp22, hocc⟩, hht_pos, hctrl12, hq_inq, hinq_tail, htail_bkt, hbkt_ht, hht_cap,
    by rw [h4]; exact hocc_pos, by rw [h5]; exact Nat.zero_le _,
    fun _ hk => by rw [h5] at hk; exact False.elim (Nat.not_lt_zero _ hk)⟩

private theorem cg_ctrl_setup_ok {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {cv g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz p : Nat}
    {scr0 scr : List (BitVec 32)} {w0 w1 w2 w3 w6 w7 w8 w9 : BitVec 32}
    (hlen : scr.length = h.scratch_cap.toNat)
    (hpref : ∀ idx, idx < g_len → scr[idx]? = scr0[idx]?)
    (hht_clr : ∀ k, k < ht_sz → scr[ht_off + k]? = some 4294967295#32)
    (hctrl_pos : 0 < ctrl_off) (hctrl_lt : ctrl_off < h.scratch_cap.toNat)
    (hctrl12 : ctrl_off + 12 ≤ q_off) (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (hw0 : w0 = BitVec.ofNat 32 occ_bkt) (hw1 : w1 = BitVec.ofNat 32 bkt_off)
    (hw2 : w2 = BitVec.ofNat 32 inq_off) (hw3 : w3 = BitVec.ofNat 32 q_off)
    (hw6 : w6 = BitVec.ofNat 32 ht_off) (hw7 : w7 = BitVec.ofNat 32 ht_sz)
    (hw9 : w9 = BitVec.ofNat 32 tail_off)
    (hp1 : 1 ≤ p) (hp22 : p ≤ 22) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off)
    (hinq_tail : inq_off + congInqWords h.cur_vars.toNat ≤ tail_off)
    (htail_bkt : tail_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat) :
    let scr' :=
      (((((((((scr.set ctrl_off w0).set (ctrl_off + 1) w1).set (ctrl_off + 2) w2).set
        (ctrl_off + 3) w3).set (ctrl_off + 4) 0#32).set (ctrl_off + 5) 0#32).set
        (ctrl_off + 6) w6).set (ctrl_off + 7) w7).set (ctrl_off + 8) w8).set
        (ctrl_off + 9) w9
    scr'.length = h.scratch_cap.toNat ∧
      CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
      (∀ idx, idx < g_len → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz := by
  intro scr'
  have hlen' : scr'.length = h.scratch_cap.toNat :=
    (cg_set10_len scr ctrl_off w0 w1 w2 w3 0#32 0#32 w6 w7 w8 w9).trans hlen
  have hctrl12_ht : ctrl_off + 12 ≤ ht_off :=
    Nat.le_trans hctrl12 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hq_inq
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hinq_tail
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans htail_bkt
          (Nat.le_trans (Nat.le_add_right _ _) hbkt_ht)))))))
  have hc12_lt : ctrl_off + 12 ≤ h.scratch_cap.toNat :=
    Nat.le_trans hctrl12_ht (Nat.le_trans (Nat.le_add_right _ _) hht_cap)
  have hck : ∀ k, k < 12 → ctrl_off + k < h.scratch_cap.toNat := fun k hk =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk ctrl_off) hc12_lt
  have hlt_a : ∀ {a b}, a < b → ctrl_off + a < ctrl_off + b := fun h => Nat.add_lt_add_left h _
  have hlt0 : ∀ k, 0 < k → ctrl_off < ctrl_off + k := fun _ hk => Nat.lt_add_of_pos_right hk
  have h0 : scr'[ctrl_off]? = some w0 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt0 9 (by decide)), cg_set_ne_of_lt (hlt0 8 (by decide)),
      cg_set_ne_of_lt (hlt0 7 (by decide)), cg_set_ne_of_lt (hlt0 6 (by decide)),
      cg_set_ne_of_lt (hlt0 5 (by decide)), cg_set_ne_of_lt (hlt0 4 (by decide)),
      cg_set_ne_of_lt (hlt0 3 (by decide)), cg_set_ne_of_lt (hlt0 2 (by decide)),
      cg_set_ne_of_lt (hlt0 1 (by decide)), cg_set_self_len hlen hctrl_lt]
  have h1 : scr'[ctrl_off + 1]? = some w1 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 1 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 1 < 8)),
      cg_set_ne_of_lt (hlt_a (by decide : 1 < 7)), cg_set_ne_of_lt (hlt_a (by decide : 1 < 6)),
      cg_set_ne_of_lt (hlt_a (by decide : 1 < 5)), cg_set_ne_of_lt (hlt_a (by decide : 1 < 4)),
      cg_set_ne_of_lt (hlt_a (by decide : 1 < 3)), cg_set_ne_of_lt (hlt_a (by decide : 1 < 2)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 1 (by decide))]
  have h2 : scr'[ctrl_off + 2]? = some w2 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 2 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 2 < 8)),
      cg_set_ne_of_lt (hlt_a (by decide : 2 < 7)), cg_set_ne_of_lt (hlt_a (by decide : 2 < 6)),
      cg_set_ne_of_lt (hlt_a (by decide : 2 < 5)), cg_set_ne_of_lt (hlt_a (by decide : 2 < 4)),
      cg_set_ne_of_lt (hlt_a (by decide : 2 < 3)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 2 (by decide))]
  have h3 : scr'[ctrl_off + 3]? = some w3 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 3 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 3 < 8)),
      cg_set_ne_of_lt (hlt_a (by decide : 3 < 7)), cg_set_ne_of_lt (hlt_a (by decide : 3 < 6)),
      cg_set_ne_of_lt (hlt_a (by decide : 3 < 5)), cg_set_ne_of_lt (hlt_a (by decide : 3 < 4)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 3 (by decide))]
  have h4 : scr'[ctrl_off + 4]? = some 0#32 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 4 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 4 < 8)),
      cg_set_ne_of_lt (hlt_a (by decide : 4 < 7)), cg_set_ne_of_lt (hlt_a (by decide : 4 < 6)),
      cg_set_ne_of_lt (hlt_a (by decide : 4 < 5)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 4 (by decide))]
  have h5 : scr'[ctrl_off + 5]? = some 0#32 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 5 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 5 < 8)),
      cg_set_ne_of_lt (hlt_a (by decide : 5 < 7)), cg_set_ne_of_lt (hlt_a (by decide : 5 < 6)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 5 (by decide))]
  have h6 : scr'[ctrl_off + 6]? = some w6 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 6 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 6 < 8)),
      cg_set_ne_of_lt (hlt_a (by decide : 6 < 7)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 6 (by decide))]
  have h7 : scr'[ctrl_off + 7]? = some w7 := by
    dsimp only [scr']
    rw [cg_set_ne_of_lt (hlt_a (by decide : 7 < 9)), cg_set_ne_of_lt (hlt_a (by decide : 7 < 8)),
      cg_set_self_len (by simp only [List.length_set, hlen]) (hck 7 (by decide))]
  have h9 : scr'[ctrl_off + 9]? = some w9 :=
    cg_set_self_len (by simp only [List.length_set, hlen]) (hck 9 (by decide))
  have hlay := cg_ctrlLayout_mk hctrl_pos hctrl_lt hctrl12 hgl_ctrl hgl_max
    (hw0 ▸ h0) (hw1 ▸ h1) (hw2 ▸ h2) (hw3 ▸ h3) h4 h5 (hw6 ▸ h6) (hw7 ▸ h7) (hw9 ▸ h9)
    hp1 hp22 hocc hocc_max hht_pos hq_inq hinq_tail htail_bkt hbkt_ht hht_cap
  have hpref' : ∀ idx, idx < g_len → scr'[idx]? = scr0[idx]? := fun idx hidx =>
    (cg_set10_ne_lt scr (Nat.lt_of_lt_of_le hidx hgl_ctrl)
      w0 w1 w2 w3 0#32 0#32 w6 w7 w8 w9).trans (hpref idx hidx)
  have hht' : CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz :=
    congHtInv_clear fun k hk =>
      (cg_set10_ne_ge scr (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 10 ≤ 12) _)
        hctrl12_ht) (Nat.le_add_right ht_off k)) w0 w1 w2 w3 0#32 0#32 w6 w7 w8 w9).trans
        (hht_clr k hk)
  exact ⟨hlen', hlay, hpref', hht'⟩

public theorem cg_ht_sz_step {v561 v547 : BitVec 64} {g_len : Nat}
    (hpos : 0 < v561.toNat) (_hlt : v561.toNat < g_len) (hv_le : v561.toNat ≤ v547.toNat)
    (hv547_le : v547.toNat ≤ 8388608)
    (hle2 : (v561 <<< BitVec.signExtend 64 1#32).toNat ≤ v547.toNat) :
    v547.toNat - (v561 <<< 1#64).toNat < v547.toNat - v561.toNat ∧
      0 < (v561 <<< 1#64).toNat ∧ (v561 <<< 1#64).toNat ≤ v547.toNat ∧
      (v561 <<< 1#64).toNat ≤ 8388608 := by
  have h63 : v561.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hv_le hv547_le) (by decide)
  have h2' : (v561 <<< 1#64).toNat = 2 * v561.toNat := cg_bv64_shl1_lt h63
  rw [cg_bv64_sext_one] at hle2
  have hlt_2 : v561.toNat < (v561 <<< 1#64).toNat := by
    rw [h2', Nat.two_mul]; exact Nat.lt_add_of_pos_right hpos
  exact ⟨Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt_2 hle2) hlt_2,
    Nat.lt_trans hpos hlt_2, hle2, Nat.le_trans hle2 hv547_le⟩

public theorem cg_occ_step {cap v g inq_w p : Nat} {v554 : BitVec 64}
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hvp : v554.toNat = 2 ^ p) (hv_ge : 16 ≤ v554.toNat)
    (hv_max : v554.toNat ≤ congOccBktMax) (_hcap : cap < 2 ^ 64)
    (_hv_3 : 3 * v554.toNat + inq_w + 12 ≤ cap - v - g)
    (hsh : (v554 <<< BitVec.signExtend 64 1#32).toNat ≤ 4194304)
    (hmul : (v554 <<< BitVec.signExtend 64 1#32).toNat * 19 + inq_w + 12 ≤ cap - v - g) :
    4194304 - (v554 <<< 1#64).toNat < 4194304 - v554.toNat ∧
      (∃ p', 4 ≤ p' ∧ p' ≤ 22 ∧ (v554 <<< 1#64).toNat = 2 ^ p') ∧
      16 ≤ (v554 <<< 1#64).toNat ∧ (v554 <<< 1#64).toNat ≤ congOccBktMax ∧
      3 * (v554 <<< 1#64).toNat + inq_w + 12 ≤ cap - v - g := by
  unfold congOccBktMax at hv_max ⊢
  rw [cg_bv64_sext_one] at hsh hmul
  have hsh' : (v554 <<< 1#64).toNat = 2 * v554.toNat :=
    cg_bv64_shl1_lt (Nat.lt_of_le_of_lt hv_max (by decide))
  have h2le : 2 * v554.toNat ≤ 4194304 := hsh' ▸ hsh
  have hp1_le : p + 1 ≤ 22 := by
    rcases Nat.lt_or_eq_of_le hp22 with hlt | rfl
    · exact hlt
    · rw [hvp] at h2le; exact absurd h2le (by decide)
  have hlt2 : v554.toNat < (v554 <<< 1#64).toNat := by
    rw [hsh', Nat.two_mul]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 16) hv_ge)
  have h3_le : 3 * (v554 <<< 1#64).toNat ≤ (v554 <<< 1#64).toNat * 19 :=
    Nat.mul_comm _ 19 ▸ Nat.mul_le_mul_right _ (by decide : 3 ≤ 19)
  exact ⟨Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt2 hsh) hlt2,
    ⟨p + 1, Nat.le_trans hp4 (Nat.le_succ _), hp1_le, by rw [hsh', hvp, Nat.pow_succ']⟩,
    Nat.le_trans hv_ge (Nat.le_of_lt hlt2), hsh,
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3_le inq_w) 12) hmul⟩

public theorem cg_ht_step {cap g p547 : Nat} {v547 : BitVec 64}
    (hp6 : 6 ≤ p547) (hp23 : p547 ≤ 23) (hvp : v547.toNat = 2 ^ p547)
    (hv_ge : 64 ≤ v547.toNat) (hv_le : v547.toNat ≤ 8388608) (_hcap : cap < 2 ^ 64)
    (_hg : g ≤ cap) (hlt : v547.toNat < 8388608)
    (hmul : 4 * v547.toNat ≤ cap - g) :
    8388608 - (v547 <<< 1#64).toNat < 8388608 - v547.toNat ∧
      (∃ p', 6 ≤ p' ∧ p' ≤ 23 ∧ (v547 <<< 1#64).toNat = 2 ^ p') ∧
      64 ≤ (v547 <<< 1#64).toNat ∧ (v547 <<< 1#64).toNat ≤ 8388608 ∧
      ((v547 <<< 1#64).toNat = 64 ∨ 2 * (v547 <<< 1#64).toNat ≤ cap - g) := by
  have hp1_le : p547 + 1 ≤ 23 := by
    rcases Nat.lt_or_eq_of_le hp23 with hltp | rfl
    · exact hltp
    · rw [hvp] at hlt; exact absurd hlt (by decide)
  have hsh' : (v547 <<< 1#64).toNat = 2 * v547.toNat :=
    cg_bv64_shl1_lt (Nat.lt_of_le_of_lt hv_le (by decide))
  have hpow : (v547 <<< 1#64).toNat = 2 ^ (p547 + 1) := by rw [hsh', hvp, Nat.pow_succ']
  have hlt2 : v547.toNat < (v547 <<< 1#64).toNat := by
    rw [hsh', Nat.two_mul]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 64) hv_ge)
  have h2m : 2 * (v547 <<< 1#64).toNat = 4 * v547.toNat := by
    rw [hsh', ← Nat.mul_assoc]
  exact ⟨Nat.sub_lt_sub_left hlt hlt2,
    ⟨p547 + 1, Nat.le_trans hp6 (Nat.le_succ _), hp1_le, hpow⟩,
    Nat.le_trans hv_ge (Nat.le_of_lt hlt2), hpow.symm ▸ cg_pow2_le_8m hp1_le,
    Or.inr (h2m.symm ▸ hmul)⟩

public theorem cg_ctrl_bundle {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {cv p : Nat} {scr0 scr : List (BitVec 32)}
    {g_len v32 v547 v551 v554 bkt_off tail_off inq_off q_off ctrl_off v561 te_init k : BitVec 64}
    (hlen : scr.length = h.scratch_cap.toNat) (hscr_lt31 : h.scratch_cap.toNat < 2 ^ 31)
    (hpref : ∀ idx, idx < g_len.toNat → scr[idx]? = scr0[idx]?)
    (hht_k : ∀ t, t < k.toNat → scr[v551.toNat + t]? = some 4294967295#32)
    (hk_ge : ¬k.toNat < v561.toNat) (hgl_pos : 0 < g_len.toNat)
    (hgl_le : g_len.toNat ≤ v32.toNat) (hv32_cap : v32.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hv554_p : v554.toNat = 2 ^ p)
    (hv554_max : v554.toNat ≤ congOccBktMax)
    (hv554_3 : 3 * v554.toNat + congInqWords h.cur_vars.toNat + 12 ≤
      h.scratch_cap.toNat - v547.toNat - g_len.toNat)
    (hpos561 : 0 < v561.toNat) (hle561 : v561.toNat ≤ v547.toNat)
    (hmax561 : v561.toNat ≤ 8388608)
    (hv551 : v551.toNat = h.scratch_cap.toNat - v547.toNat)
    (hbkt : bkt_off.toNat = h.scratch_cap.toNat - v547.toNat - v554.toNat)
    (htail : tail_off.toNat = h.scratch_cap.toNat - v547.toNat - 2 * v554.toNat)
    (hinq : inq_off.toNat =
      h.scratch_cap.toNat - v547.toNat - 2 * v554.toNat - congInqWords h.cur_vars.toNat)
    (hq : q_off.toNat =
      h.scratch_cap.toNat - v547.toNat - 3 * v554.toNat - congInqWords h.cur_vars.toNat)
    (hctrl : ctrl_off.toNat =
      h.scratch_cap.toNat - v547.toNat - 3 * v554.toNat - congInqWords h.cur_vars.toNat - 12) :
    let scr' :=
      (((((((((scr.set ctrl_off.toNat (BitVec.setWidth 32 v554)).set (ctrl_off.toNat + 1)
        (BitVec.setWidth 32 bkt_off)).set (ctrl_off.toNat + 2)
        (BitVec.setWidth 32 inq_off)).set (ctrl_off.toNat + 3)
        (BitVec.setWidth 32 q_off)).set (ctrl_off.toNat + 4) 0#32).set
        (ctrl_off.toNat + 5) 0#32).set (ctrl_off.toNat + 6)
        (BitVec.setWidth 32 v551)).set (ctrl_off.toNat + 7)
        (BitVec.setWidth 32 v561)).set (ctrl_off.toNat + 8)
        (BitVec.setWidth 32 te_init)).set (ctrl_off.toNat + 9)
        (BitVec.setWidth 32 tail_off)
    scr'.length = h.scratch_cap.toNat ∧
      CongCtrlLayout h scr' g_len.toNat ctrl_off.toNat v554.toNat bkt_off.toNat tail_off.toNat
        inq_off.toNat q_off.toNat v551.toNat v561.toNat ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len.toNat v551.toNat v561.toNat := by
  let cap := h.scratch_cap.toNat; let a := cap - v547.toNat
  let inqw := congInqWords h.cur_vars.toNat
  have h12_pos : 0 < a - g_len.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_trans (Nat.le_add_left 12 _) hv554_3)
  have hgl_lt_a : g_len.toNat < a := Nat.lt_of_sub_pos h12_pos
  have hv547_le_cap : v547.toNat ≤ cap :=
    Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hgl_lt_a))
  have hsum : 3 * v554.toNat + inqw + 12 + g_len.toNat ≤ a :=
    Nat.add_le_of_le_sub (Nat.le_of_lt hgl_lt_a) hv554_3
  have h3i12 : 3 * v554.toNat + inqw + 12 ≤ a := Nat.le_trans (Nat.le_add_right _ _) hsum
  have h3i : 3 * v554.toNat + inqw ≤ a := Nat.le_trans (Nat.le_add_right _ _) h3i12
  have h2i : 2 * v554.toNat + inqw ≤ a :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) inqw) h3i
  have h2m : 2 * v554.toNat ≤ a := Nat.le_trans (Nat.le_add_right _ _) h2i
  have h3_eq : 3 * v554.toNat = 2 * v554.toNat + v554.toNat := by rw [Nat.succ_mul]
  have h2_eq : 2 * v554.toNat = v554.toNat + v554.toNat := Nat.two_mul _
  have hgl_le_ctrl : g_len.toNat ≤ ctrl_off.toNat := by
    rw [hctrl, ← Nat.sub_add_eq, ← Nat.sub_add_eq]
    exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hsum)
  have hctrl_add12 : ctrl_off.toNat + 12 ≤ q_off.toNat := by
    rw [hctrl, hq, ← Nat.sub_add_eq a (3 * v554.toNat) inqw]
    exact Nat.le_of_eq (cg_sub_add_cancel_ge h3i12)
  have hq_add : q_off.toNat + v554.toNat ≤ inq_off.toNat := by
    rw [hq, hinq]
    change a - 3 * v554.toNat - inqw + v554.toNat ≤ a - 2 * v554.toNat - inqw
    rw [← Nat.sub_add_eq a (3 * v554.toNat) inqw, ← Nat.sub_add_eq a (2 * v554.toNat) inqw,
      h3_eq, Nat.add_right_comm (2 * v554.toNat) v554.toNat inqw]
    exact Nat.le_of_eq (cg_sub_sub_add_eq (by
      rwa [Nat.add_right_comm (2 * v554.toNat) inqw v554.toNat, ← h3_eq]))
  have hinq_add : inq_off.toNat + inqw ≤ tail_off.toNat := by
    rw [hinq, htail]; exact Nat.le_of_eq (cg_sub_add_cancel_ge h2i)
  have htail_add : tail_off.toNat + v554.toNat ≤ bkt_off.toNat := by
    rw [htail, hbkt, h2_eq]; exact Nat.le_of_eq (cg_sub_sub_add_eq (h2_eq ▸ h2m))
  have hbkt_add : bkt_off.toNat + v554.toNat ≤ v551.toNat := by
    rw [hbkt, hv551]; exact Nat.le_of_eq (Nat.sub_add_cancel
      (Nat.le_trans (Nat.le_add_right _ _) (h2_eq ▸ h2m)))
  have hv551_add : v551.toNat + v561.toNat ≤ cap := by
    rw [hv551]
    exact Nat.le_trans (Nat.add_le_add_left hle561 _)
      (Nat.le_of_eq (Nat.sub_add_cancel hv547_le_cap))
  have hlt32 : ∀ {n}, n ≤ cap → n < 2 ^ 32 := fun hn =>
    Nat.lt_of_le_of_lt hn (Nat.lt_trans hscr_lt31 (by decide))
  have hctrl_lt : ctrl_off.toNat < cap :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 12))
      (Nat.le_trans hctrl_add12 (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans hq_add (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans hinq_add (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans htail_add (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans hbkt_add (Nat.le_trans (Nat.le_add_right _ _) hv551_add))))))))))
  have hsub2 : ∀ x : Nat, a - x ≤ cap := fun _ => Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  exact cg_ctrl_setup_ok hlen hpref
    (fun t ht => hht_k t (Nat.lt_of_lt_of_le ht (Nat.le_of_not_lt hk_ge)))
    (Nat.lt_of_lt_of_le hgl_pos hgl_le_ctrl) hctrl_lt hctrl_add12 hgl_le_ctrl
    (Nat.le_trans hgl_le hv32_cap)
    (cg_bv32_trunc_eq_ofNat v554 (Nat.lt_of_le_of_lt hv554_max (by decide)))
    (cg_bv32_trunc_eq_ofNat bkt_off (hlt32 (hbkt.symm ▸ hsub2 _)))
    (cg_bv32_trunc_eq_ofNat inq_off (hlt32 (hinq.symm ▸ Nat.le_trans (Nat.sub_le _ _) (hsub2 _))))
    (cg_bv32_trunc_eq_ofNat q_off (hlt32 (hq.symm ▸ Nat.le_trans (Nat.sub_le _ _) (hsub2 _))))
    (cg_bv32_trunc_eq_ofNat v551 (hlt32 (hv551.symm ▸ Nat.sub_le _ _)))
    (cg_bv32_trunc_eq_ofNat v561 (Nat.lt_of_le_of_lt hmax561 (by decide)))
    (cg_bv32_trunc_eq_ofNat tail_off (hlt32 (htail.symm ▸ hsub2 _)))
    (Nat.le_trans (by decide : 1 ≤ 4) hp4) hp22 hv554_p hv554_max hpos561
    hq_add hinq_add htail_add hbkt_add hv551_add

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
