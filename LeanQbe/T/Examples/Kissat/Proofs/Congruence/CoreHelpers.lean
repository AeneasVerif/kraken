/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Logic.FrameCalc

/-!
# Shared Pure & Heap-Framing Helpers for Congruence Proofs (`Proofs.Congruence.CoreHelpers`)

Shared state-preservation helpers (`cgOverlay`, `UnitHdrFrame`, `CongCoreState`, and
transition lemmas across `assign_unit`, `dense_propagate`, `mark_trail`, and `unit_fold`)
reused by `kissat_congruence_unit_fold` and `kissat_congruence_equiv_fold`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Sub-Footprint Overlay on `ArrVals` -/

/-- Overlay array values from `vs_sub` on tags `a ∈ sub`, keeping `vs_rest` elsewhere. -/
@[expose] public def cgOverlay (sub : List ArrayFieldTag) (vs_sub vs_rest : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs_rest a

public theorem cgOverlay_mem {sub : List ArrayFieldTag} {vs_sub vs_rest : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) :
    cgOverlay sub vs_sub vs_rest a = vs_sub a := by
  simp [cgOverlay, ha]

public theorem cgOverlay_not_mem {sub : List ArrayFieldTag} {vs_sub vs_rest : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) :
    cgOverlay sub vs_sub vs_rest a = vs_rest a := by
  simp [cgOverlay, ha]

public theorem cgOverlay_arrLensOk {h h' : FullHdr} {big sub : List ArrayFieldTag}
    {vs_sub vs_rest : ArrVals} (hcfg : h.CfgEq h')
    (h_sub : ArrLensOk h' sub vs_sub) (h_rest : ArrLensOk h big vs_rest) :
    ArrLensOk h' big (cgOverlay sub vs_sub vs_rest) := by
  intro a ha
  by_cases hs : a ∈ sub
  · rw [cgOverlay_mem hs]; exact h_sub a hs
  · rw [cgOverlay_not_mem hs]
    rw [expectedArrLen_congr_hdr hcfg a]
    exact h_rest a ha

public theorem cgOverlay_arrSet {h : FullHdr} {big sub : List ArrayFieldTag}
    {vs_sub vs_rest : ArrVals} (hsub : sub ⊆ big)
    (hnd_big : big.Nodup) (hnd_sub : sub.Nodup) :
    ArrSet h big (cgOverlay sub vs_sub vs_rest) =
      (ArrSet h sub vs_sub ⋆ ArrSet h (big.filter (· ∉ sub)) vs_rest) := by
  rw [ArrSet.carve (h := h) (as := big) sub hsub hnd_big hnd_sub]
  congr 1
  · exact ArrSet.congr_vals fun a ha => cgOverlay_mem ha
  · exact ArrSet.congr_vals fun a ha => by
      have hf := (List.mem_filter.mp ha).2
      simp only [decide_eq_true_eq] at hf
      exact cgOverlay_not_mem hf

/-! ## 2. Shared Header Frame & Core State -/

/-- Common header frame preserved by `unit_fold` and `equiv_fold`. -/
public structure UnitHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  fuel : h'.fuel = h.fuel
  arena_len : h'.arena_len = h.arena_len
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  extend_len : h'.extend_len = h.extend_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_eq : h'.d = h.d

public theorem UnitHdrFrame.refl (h : FullHdr) : UnitHdrFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem UnitHdrFrame.trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : UnitHdrFrame h₁ h₂) (h₂₃ : UnitHdrFrame h₂ h₃) : UnitHdrFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.fuel.trans h₁₂.fuel,
    h₂₃.arena_len.trans h₁₂.arena_len, h₂₃.tmp_len.trans h₁₂.tmp_len,
    h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.extend_len.trans h₁₂.extend_len,
    h₂₃.delayed_len.trans h₁₂.delayed_len, h₂₃.d_eq.trans h₁₂.d_eq⟩

/-- Bundled congruence core state invariant relative to initial `(h0, vs0)`. -/
public structure CongCoreState (F0 : CNF Nat) (F_cur : List (List Nat))
    (big : List ArrayFieldTag) (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop where
  arr_lens : ArrLensOk h big vs
  core : CongDenseCore F0 F_cur h vs
  hdr : UnitHdrFrame h0 h
  arena_refs : arenaClauseRefs vs.arena h.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  repr_inv : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr
  glue_used23_eq : vs.glue_used[23]? = vs0.glue_used[23]?

public theorem cg_coreDense_to_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hdc : CongDenseCore F0 F_cur h vs) :
    Level0WitnessInv F0 F_cur h vs :=
  hdc.witness.toLevel0 hdc.cur_level_zero

public theorem cg_coreState_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h big vs) (hcore : CongDenseCore F0 F_cur h vs)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr) :
    CongCoreState F0 F_cur big h h vs vs :=
  ⟨hlen, hcore, UnitHdrFrame.refl h, rfl, hrepr, rfl⟩

public theorem cg_coreState_of_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 h : FullHdr} {vs0 vs vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hst : CongCoreState F0 F_cur big h0 h vs0 vs)
    (hpost : AssignUnitPost F0 F_cur h
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vs vs' lit ok) :
    CongCoreState F0 F_cur big h0
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vs0 vs' := by
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hna_ar : ArrayFieldTag.arena ∉ assignUnitArrs := by decide
  have hna_wv : ArrayFieldTag.watch_vec ∉ assignUnitArrs := by decide
  have hna_ws : ArrayFieldTag.watch_stk ∉ assignUnitArrs := by decide
  have hna_rp : ArrayFieldTag.repr ∉ assignUnitArrs := by decide
  have har' : vs'.arena = vs.arena := hpost.unowned_eq .arena hna_ar
  have hwv' : vs'.watch_vec = vs.watch_vec := hpost.unowned_eq .watch_vec hna_wv
  have hws' : vs'.watch_stk = vs.watch_stk := hpost.unowned_eq .watch_stk hna_ws
  have hrp' : vs'.repr = vs.repr := hpost.unowned_eq .repr hna_rp
  have hlen' : ArrLensOk h' big vs' :=
    cg_arrLensOk_merge hhdr.cfg hst.arr_lens hpost.ok_post.arr_lens hpost.unowned_eq
  have hcore' := cg_congDenseCore_of_assignUnit hst.core hhdr.cfg hhdr.cur_vars hhdr.arena_len
    rfl rfl hpost.ok_post.propagated_le hpost.ok_post.trail_end_le har' hwv' hws'
    hpost.ok_post.trail_ok hpost.cur_level_zero
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har', show h'.arena_len = h.arena_len from rfl]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp', show h'.cur_vars = h.cur_vars from rfl]; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hpost.unowned_eq .glue_used (by decide)]
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩

private theorem cg_level0WitnessInv_overlay_denseProp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs' vs : ArrVals}
    (hlw : Level0WitnessInv F0 F_cur h' vs') :
    Level0WitnessInv F0 F_cur h' (cgOverlay densePropArrs vs' vs) := by
  rcases hlw with ⟨h0, hext, hinc, har_inv, hwt_inv, htl, htn, hvd, hvf, hvt, hlv, hls, htp,
    hrsn, hsrch⟩
  have hva : (cgOverlay densePropArrs vs' vs).values = vs'.values :=
    cgOverlay_mem (a := .values) (by decide)
  have hlv_eq : (cgOverlay densePropArrs vs' vs).level = vs'.level :=
    cgOverlay_mem (a := .level) (by decide)
  have hrs : (cgOverlay densePropArrs vs' vs).reason = vs'.reason :=
    cgOverlay_mem (a := .reason) (by decide)
  have htr : (cgOverlay densePropArrs vs' vs).trail = vs'.trail :=
    cgOverlay_mem (a := .trail) (by decide)
  have htp_eq : (cgOverlay densePropArrs vs' vs).trail_pos = vs'.trail_pos :=
    cgOverlay_mem (a := .trail_pos) (by decide)
  have har : (cgOverlay densePropArrs vs' vs).arena = vs'.arena :=
    cgOverlay_mem (a := .arena) (by decide)
  have hwv : (cgOverlay densePropArrs vs' vs).watch_vec = vs'.watch_vec :=
    cgOverlay_mem (a := .watch_vec) (by decide)
  have hws : (cgOverlay densePropArrs vs' vs).watch_stk = vs'.watch_stk :=
    cgOverlay_mem (a := .watch_stk) (by decide)
  exact ⟨h0, hext, hinc,
    by simpa only [har] using har_inv,
    by simpa only [har, hwv, hws] using hwt_inv,
    by simpa only [htr] using htl,
    by simpa only [htr] using htn,
    by simpa only [hva] using hvd,
    by simpa only [hva] using hvf,
    by simpa only [hva, htr] using hvt,
    by simpa only [hva, hlv_eq] using hlv,
    by simpa only [hva, hlv_eq] using hls,
    by simpa only [htp_eq, htr] using htp,
    by simpa only [hva, hlv_eq, hrs] using hrsn,
    by simpa only [har] using hsrch⟩

public theorem cg_coreState_of_denseProp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur big h0 h vs0 vs)
    (hd : DensePropFrame h h' vs vs')
    (hdb' : DenseHdrBounds h')
    (hlen_dp : ArrLensOk h' densePropArrs vs')
    (hlw' : Level0WitnessInv F0 F_cur h' vs')
    (hnodup' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hte_le : h.trail_end.toNat ≤ h'.trail_end.toNat) :
    CongCoreState F0 F_cur big h0 h' vs0 (cgOverlay densePropArrs vs' vs) := by
  let vs_m := cgOverlay densePropArrs vs' vs
  have har_eq : vs_m.arena = vs'.arena := cgOverlay_mem (a := .arena) (by decide)
  have hwv_eq : vs_m.watch_vec = vs'.watch_vec := cgOverlay_mem (a := .watch_vec) (by decide)
  have hws_eq : vs_m.watch_stk = vs'.watch_stk := cgOverlay_mem (a := .watch_stk) (by decide)
  have hft_eq : vs_m.frame_trail = vs.frame_trail :=
    cgOverlay_not_mem (a := .frame_trail) (by decide)
  have hrp_eq : vs_m.repr = vs.repr := cgOverlay_not_mem (a := .repr) (by decide)
  have hd_m : DensePropFrame h h' vs vs_m :=
    ⟨hd.hdr, hd.arena_len, hd.wlen, hd.fuel, hd.dense_mode,
      hwv_eq.trans hd.watch_vec, hws_eq.trans hd.watch_stk,
      by rw [har_eq]; exact hd.arena_refs,
      fun idx hi => by rw [har_eq]; exact hd.arena_tail idx hi⟩
  have hlw_m := cg_level0WitnessInv_overlay_denseProp (vs := vs) hlw'
  have hnodup_m : ArenaVarsNodup h'.arena_len.toNat vs_m.arena := by
    rw [har_eq]; exact hnodup'
  have hcore' := cg_congDenseCore_of_denseProp hst.core hd_m hdb' hlw_m hnodup_m hft_eq hte_le
  have hlen' := cgOverlay_arrLensOk hd.hdr.cfg hlen_dp hst.arr_lens
  have hd_eq : h'.d = h.d := by
    have hmv : h'.d.mv = h.d.mv := congrArg (fun c => c.mv) hd.hdr.cfg
    have hnc : h'.d.nc = h.d.nc := congrArg (fun c => c.nc) hd.hdr.cfg
    have hcu := hd.hdr.d_cur
    have hva := hd.hdr.d_val
    rcases hda : h.d with ⟨m1, n1, c1, v1⟩
    rcases hdb : h'.d with ⟨m2, n2, c2, v2⟩
    simp only [hda, hdb] at hmv hnc hcu hva
    subst hmv; subst hnc; subst hcu; subst hva; rfl
  have hhdr' : UnitHdrFrame h h' :=
    ⟨hd.hdr.cfg, hd.hdr.cur_vars, hd.fuel, hd.arena_len, hd.hdr.tmp_len, hd.hdr.min_clr_len,
      hd.hdr.extend_len, hd.hdr.delayed_len, hd_eq⟩
  have hrefs' : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [hd_m.arena_refs]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hrp_eq, hd.hdr.cur_vars]; exact hst.repr_inv
  have hgu' : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs_m.glue_used = vs.glue_used from cgOverlay_not_mem (a := .glue_used) (by decide)]
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr.trans hhdr', hrefs', hrepr', hgu'⟩

public theorem cg_coreState_of_markTrail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {repr' tmk' : List (BitVec 32)}
    (hst : CongCoreState F0 F_cur big h0 h vs0 vs)
    (hlen_mt : ArrLensOk h congMarkTrailArrs ((vs.set .repr repr').set .tarjan_mark tmk'))
    (hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    CongCoreState F0 F_cur big h0 h vs0 ((vs.set .repr repr').set .tarjan_mark tmk') := by
  let vs' := (vs.set .repr repr').set .tarjan_mark tmk'
  have hun : ∀ a, a ∉ congMarkTrailArrs → vs' a = vs a := fun a ha => by
    have hnr : a ≠ .repr := fun he => ha (he ▸ (by decide))
    have hnt : a ≠ .tarjan_mark := fun he => ha (he ▸ (by decide))
    dsimp only [vs']
    rw [ArrVals.get_set_ne _ hnt tmk', ArrVals.get_set_ne _ hnr repr']
  have hlen' : ArrLensOk h big vs' := fun a ha => by
    by_cases hr : a = .repr
    · subst hr; exact hlen_mt .repr (by decide)
    · by_cases ht : a = .tarjan_mark
      · subst ht; exact hlen_mt .tarjan_mark (by decide)
      · have hne : vs' a = vs a := by
          dsimp only [vs']
          rw [ArrVals.get_set_ne _ ht tmk', ArrVals.get_set_ne _ hr repr']
        rw [hne]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    rfl (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]
    exact hst.arena_refs
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩

public theorem cg_coreState_of_unitFold {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur big h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_uf : ArrLensOk h' congUnitFoldArrs vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hrefs_uf : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr) :
    CongCoreState F0 F_cur big h0 h' vs0 (cgOverlay congUnitFoldArrs vs' vs) := by
  let vs_m := cgOverlay congUnitFoldArrs vs' vs
  have heq_uf : ∀ a ∈ congUnitFoldArrs, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq_uf .values (by decide)) (heq_uf .level (by decide)) (heq_uf .reason (by decide))
    (heq_uf .trail (by decide)) (heq_uf .trail_pos (by decide)) (heq_uf .frame_trail (by decide))
    (heq_uf .arena (by decide)) (heq_uf .watch_vec (by decide)) (heq_uf .watch_stk (by decide))
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_uf hst.arr_lens
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs_m.arena = vs'.arena from heq_uf .arena (by decide), hrefs_uf]
    exact hst.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [show vs_m.repr = vs'.repr from heq_uf .repr (by decide)]
    exact hrepr'
  have hgu_m : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs_m.glue_used = vs.glue_used from cgOverlay_not_mem (a := .glue_used) (by decide)]
    exact hst.glue_used23_eq
  exact ⟨hlen_m, hcore_m, hst.hdr.trans hhdr, hrefs_m, hrepr_m, hgu_m⟩

public theorem cg_coreState_of_merge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 h h' : FullHdr} {vs0 vs vs_m : ArrVals}
    (hst : CongCoreState F0 F_cur big h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hdb' : DenseHdrBounds h')
    (hlen_m : ArrLensOk h' congMergeArrs vs_m)
    (htr' : ClauseTrailOk F0 F_cur h' vs_m)
    (hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs.arena vs_m.watch_vec vs_m.watch_stk)
    (hcl' : h'.cur_level = 0#64) (hdm' : h'.dense_mode = h.dense_mode)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr)
    (h_ft_le : ∀ L ≤ 0, (vs.frame_trail[L]?.getD 0#32).toNat ≤ h'.trail_end.toNat)
    (hgu' : vs_m.glue_used[23]? = vs.glue_used[23]?) :
    CongCoreState F0 F_cur big h0 h' vs0 (cgOverlay congMergeArrs vs_m vs) := by
  let vs' := cgOverlay congMergeArrs vs_m vs
  have hva : vs'.values = vs_m.values := cgOverlay_mem (a := .values) (by decide)
  have hlv : vs'.level = vs_m.level := cgOverlay_mem (a := .level) (by decide)
  have hrs : vs'.reason = vs_m.reason := cgOverlay_mem (a := .reason) (by decide)
  have htr : vs'.trail = vs_m.trail := cgOverlay_mem (a := .trail) (by decide)
  have htp : vs'.trail_pos = vs_m.trail_pos := cgOverlay_mem (a := .trail_pos) (by decide)
  have hwv : vs'.watch_vec = vs_m.watch_vec := cgOverlay_mem (a := .watch_vec) (by decide)
  have hws : vs'.watch_stk = vs_m.watch_stk := cgOverlay_mem (a := .watch_stk) (by decide)
  have hrp : vs'.repr = vs_m.repr := cgOverlay_mem (a := .repr) (by decide)
  have har : vs'.arena = vs.arena := cgOverlay_not_mem (a := .arena) (by decide)
  have hft : vs'.frame_trail = vs.frame_trail :=
    cgOverlay_not_mem (a := .frame_trail) (by decide)
  rcases hst.core.witness with ⟨_, _, har_inv0, _, _⟩
  have har_inv' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    rw [har, hhdr.cur_vars, hhdr.arena_len]; exact har_inv0
  have hwt_inv' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [har, hwv, hws]; exact hmw'
  rcases htr' with ⟨hext, hinc, hcl_le, htl, htn, hvd, hneg, htvt, hpon, hlv_le, hdec, hl_inh,
    hls, htp_inv, hrsn, _, _, _⟩
  have hzero : ∀ i < h'.trail_end.toNat,
      (vs_m.level[(vs_m.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    intro i hi
    have hle := hlv_le _ (htl i hi) (htvt i hi)
    rw [hcl'] at hle
    exact Nat.le_zero.mp hle
  have hwit' : CoreWitnessInv F0 F_cur h' vs' := by
    refine ⟨hext, hinc, har_inv', hwt_inv', hcl_le,
      by simpa only [htr] using htl,
      by simpa only [htr] using htn,
      by simpa only [hva] using hvd,
      by simpa only [hva] using hneg,
      by simpa only [hva, htr] using htvt,
      by simpa only [hva, hlv, htr] using hpon,
      by simpa only [hva, hlv] using hlv_le,
      by simpa only [hlv, htr, hrs] using hdec,
      by simpa only [hlv, htr] using hl_inh,
      by simpa only [hva, hlv] using hls,
      by simpa only [htp, htr] using htp_inv,
      by simpa only [hrs, hlv, hva] using hrsn,
      ?_, ?_, ?_, ?_, ?_, by rw [har, hhdr.arena_len]; exact hst.core.witness.srch_ok⟩
    · intro L hL
      rw [hcl'] at hL
      rw [hft]; exact h_ft_le L (by simpa only [BitVec.toNat_ofNat] using hL)
    · intro L1 L2 h12 h2
      rw [hcl'] at h2
      have hL1 : L1 = 0 := by simp at h2; omega
      have hL2 : L2 = 0 := by simp at h2; omega
      subst hL1; subst hL2; exact Nat.le_refl _
    · intro L h1L hL
      rw [hcl'] at hL
      simp at hL; omega
    · intro idx hi
      dsimp only
      intro hne
      have hrz : vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 := by
        rw [hrs, htr]; exact hrsn _ (htl idx hi) (htvt idx hi) (hzero idx hi)
      exact absurd hrz hne
    · intro idx hi
      dsimp only
      intro hne
      have hrz : vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 := by
        rw [hrs, htr]; exact hrsn _ (htl idx hi) (htvt idx hi) (hzero idx hi)
      exact absurd hrz hne
  have hdnz' : h'.dense_mode ≠ 0#64 := by rw [hdm']; exact hst.core.dense_nonzero
  have hnodup' : ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
    rw [har, hhdr.arena_len]; exact hst.core.nodup
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hdb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hwit', hnodup', hcl', hdnz'⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_m hst.arr_lens
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har, hhdr.arena_len]; exact hst.arena_refs
  have hrepr_out : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp]; exact hrepr'
  have hgu_out : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs_m.glue_used from cgOverlay_mem (a := .glue_used) (by decide), hgu']
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr_out, hgu_out⟩

public theorem cg_coreState_set_tarjan {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {tmk' : List (BitVec 32)}
    (hst : CongCoreState F0 F_cur big h0 h vs0 vs)
    (htmk_len : tmk'.length = 2 * h.max_vars.toNat) :
    CongCoreState F0 F_cur big h0 h vs0 (vs.set .tarjan_mark tmk') := by
  let vs' := vs.set .tarjan_mark tmk'
  have hun : ∀ a, a ≠ .tarjan_mark → vs' a = vs a := fun a ha =>
    ArrVals.get_set_ne vs ha tmk'
  have hlen' : ArrLensOk h big vs' := fun a ha => by
    by_cases ht : a = .tarjan_mark
    · subst ht; exact htmk_len
    · rw [hun a ht]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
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

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
