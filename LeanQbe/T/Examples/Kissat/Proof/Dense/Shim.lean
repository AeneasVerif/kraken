/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Src.Dense
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_count_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_flush_units
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate_literal
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate_unit
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_extended
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_mode
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_nosort
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_watch_large_clauses
import LeanQbe.T.Examples.Kissat.Spec.Arena
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy Bridge, Callee Adapters & Wrappers for `Proof.Dense.Cert` (`Proof.Dense.Shim`)

Bridges legacy `FullMem` / `FullM6HdrMem` contracts (`Proof.Dense.Spec`, `Proof.Backtrack.Spec`,
`Proof.Clause.Spec`, `Proof.Collect.Spec`, `Proof.PropSearch.Spec`, `Proof.Watch.Spec`) to the
small-footprint FrameCalc WP proofs in `Proofs.Dense.*` via `denseExtraFrame`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Dense.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Per-Footprint Extra-State Predicates & Frame Instances -/

/-- Extra-state invariant for `kissat_watch_large_clauses` (`watchLargeArrs`). -/
@[expose] public def WatchLargePEx (s0 s_ex : FullState) (h : FullHdr) : Prop :=
  s_ex = s0 ∧ h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat

/-- Extra-state invariant for `kissat_dense_propagate{,_literal}` (`densePropArrs`). -/
@[expose] public def DensePropPEx (c : FullCfg) (s0 s_ex : FullState) (h : FullHdr) : Prop :=
  FullLitMarksClear c s_ex ∧
  (∀ i < 8,
    let cr := s_ex.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
    cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s0) ∧
  (s_ex.core.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat ∧
  s_ex.core.repr = s0.core.repr ∧ s_ex.core.tmp = s0.core.tmp ∧
  s_ex.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
  s_ex.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
  s_ex.scratch.scratch_buf = s0.scratch.scratch_buf ∧
  s_ex.scratch.work_stk1 = s0.scratch.work_stk1 ∧
  s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
  s_ex.scratch.glue_used = s0.scratch.glue_used

/-- Extra-state invariant for `kissat_dense_{propagate_unit,flush_units}` (`denseUnitArrs`). -/
@[expose] public def DenseUnitPEx (c : FullCfg) (s0 s_ex : FullState) (_ : FullHdr) : Prop :=
  FullLitMarksClear c s_ex ∧
  (∀ i < 8,
    let cr := s_ex.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
    cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s0) ∧
  s_ex.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
  s_ex.scratch.red_refs = s0.scratch.red_refs ∧
  s_ex.scratch.scratch_buf = s0.scratch.scratch_buf ∧
  s_ex.scratch.work_stk1 = s0.scratch.work_stk1 ∧
  s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
  s_ex.scratch.sim_sig = s0.scratch.sim_sig

/-- Extra-state invariant for `kissat_resume_sparse_{nosort,mode}` (`resumeSparseArrs`). -/
@[expose] public def ResumeSparsePEx (c : FullCfg) (s_ex : FullState) (h : FullHdr) : Prop :=
  FullLitMarksClear c s_ex ∧ (s_ex.core.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat

/-- Extra-state invariant for `kissat_enter_dense_mode{,_extended}` (`enterDenseArrs`). -/
@[expose] public def EnterDensePEx (c : FullCfg) (s_ex : FullState) (h : FullHdr) : Prop :=
  FullLitMarksClear c s_ex ∧ FrameDecOk h s_ex.core.frame_dec ∧
  h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat

public abbrev watchLargeFrame (c : FullCfg) (s0 : FullState) :=
  denseExtraFrame c watchLargeArrs (WatchLargePEx s0)

public abbrev densePropFrame (c : FullCfg) (s0 : FullState) :=
  denseExtraFrame c densePropArrs (DensePropPEx c s0)

public abbrev denseUnitFrame (c : FullCfg) (s0 : FullState) :=
  denseExtraFrame c denseUnitArrs (DenseUnitPEx c s0)

public abbrev resumeSparseFrame (c : FullCfg) :=
  denseExtraFrame c resumeSparseArrs (ResumeSparsePEx c)

public abbrev enterDenseFrame (c : FullCfg) :=
  denseExtraFrame c enterDenseArrs (EnterDensePEx c)

public theorem watchLargeFrame_congr (c : FullCfg) (s0 : FullState) :
    ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end →
      h'.propagated = h.propagated → watchLargeFrame c s0 hp h = watchLargeFrame c s0 hp h' :=
  fun _ _ _ hfr hte hpr => denseExtraFrame_congr hfr fun _ => by
    simp only [WatchLargePEx, hfr.cur_vars, hte, hpr]

public theorem densePropFrame_congr (c : FullCfg) (s0 : FullState) :
    ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end →
      densePropFrame c s0 hp h = densePropFrame c s0 hp h' :=
  fun _ _ _ hfr hte => denseExtraFrame_congr hfr fun _ => by simp only [DensePropPEx, hte]

public theorem denseUnitFrame_congr (c : FullCfg) (s0 : FullState) :
    ∀ hp h h', DenseHdrFrame h h' → denseUnitFrame c s0 hp h = denseUnitFrame c s0 hp h' :=
  fun _ _ _ hfr => denseExtraFrame_congr hfr fun _ => Iff.rfl

public theorem resumeSparseFrame_congr (c : FullCfg) :
    ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end →
      resumeSparseFrame c hp h = resumeSparseFrame c hp h' :=
  fun _ _ _ hfr hte => denseExtraFrame_congr hfr fun _ => by simp only [ResumeSparsePEx, hte]

public theorem enterDenseFrame_congr (c : FullCfg) :
    ∀ hp h h', DenseHdrFrame h h' → h'.cur_level = h.cur_level →
      h'.trail_end = h.trail_end → h'.propagated = h.propagated →
      enterDenseFrame c hp h = enterDenseFrame c hp h' :=
  fun _ _ _ hfr hcl hte hpr => denseExtraFrame_congr hfr fun _ => by
    simp only [EnterDensePEx, FrameDecOk, hfr.cur_vars, hcl, hte, hpr]

/-- Stage-2a arena-refs precondition for `dense_propagate` and `dense_flush_units`. -/
@[expose] public def DenseArenaRefsPre (s0 : FullState) (h : FullHdr) (vs : ArrVals) : Prop :=
  arenaClauseRefs vs.arena h.arena_len.toNat = fullArenaClauseRefs s0

/-- Stage-2a propagation frame for `dense_propagate` and `dense_flush_units`. -/
@[expose] public def DensePropCallPFr (h h' : FullHdr) (vs vs' : ArrVals) : Prop :=
  h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧ h'.fuel = h.fuel ∧
  (h.dense_mode ≠ 0#64 → h'.dense_mode ≠ 0#64) ∧
  arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat

public theorem densePropCallPFr_ops (s0 : FullState) :
    PropFrameOps (DenseArenaRefsPre s0) DensePropCallPFr :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, id, rfl⟩,
   fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
     h2.2.2.2.1.trans h1.2.2.2.1, fun hdm => h2.2.2.2.2.1 (h1.2.2.2.2.1 hdm),
     h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩,
   fun h1 => h1, fun h1 => h1.1, fun h1 => h1.2.1, fun hdm h1 => h1.2.2.2.2.1 hdm,
   fun hpre hfr => hfr.2.2.2.2.2.trans hpre⟩

/-- Stage-2a header frame for `resume_sparse_{nosort,mode}`. -/
@[expose] public def ResumeSparseHFr (h h' : FullHdr) : Prop := h.CfgEq h'

public theorem resumeSparseHFr_ops : HdrFrameOps ResumeSparseHFr :=
  ⟨fun _ => rfl, fun h1 h2 => h1.trans h2, id, fun h => h.cfg⟩

/-- Trivial M6 extension relation for `resume_sparse_{nosort,mode}`. -/
@[expose] public def ResumeSparseExtRel (_ _ : List (BitVec 64)) : Prop := True

/-- Stage-2a header frame for `enter_dense_mode{,_extended}`. -/
@[expose] public def EnterDenseHFr (h h' : FullHdr) : Prop :=
  h.CfgEq h' ∧ h'.cur_vars = h.cur_vars

public theorem enterDenseHFr_ops : HdrFrameOps EnterDenseHFr :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩,
   fun h => h.1, fun h => ⟨h.cfg, h.cur_vars⟩⟩

/-! ## 2. Small Helper Lemmas for State Reconstruction & Invariants -/

private theorem open_dense_with {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    {P_ex : FullState → FullHdr → Prop} {s_ex s' : FullState} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hlen' : s'.LengthsOk c) (hel' : s'.scratch.extend_len ≤ c.extend_cap)
    (hlen_ex : s_ex.LengthsOk c)
    (hin' : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout' : ∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a)
    (hP' : P_ex s_ex (toFullHdr c s')) (hm' : (FullMem c s' ⋆ R) m') :
    (Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') as vs' ⋆
      denseExtraFrame c as P_ex c.hdr (toFullHdr c s') ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd] at hm'
  have ha1 : ArrSet (toFullHdr c s') as (toArrVals s') = ArrSet (toFullHdr c s') as vs' :=
    ArrSet.congr_vals hin'
  have ha2 : ArrSet (toFullHdr c s') (denseExtraTags as) (toArrVals s') =
      ArrSet (toFullHdr c s') (denseExtraTags as) (toArrVals s_ex) :=
    ArrSet.congr_vals fun a ha => hout' a (by
      simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  obtain ⟨_, _, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hel := hdr_extend_len_toNat hel'
  have hm1 : ((Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') as vs') ⋆
      (ArrSet (toFullHdr c s') (denseExtraTags as) (toArrVals s_ex) ⋆ c.pad) ⋆ R) m' := by
    rw [ha1] at hm'
    have hm2 : ((Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') as vs') ⋆
        (ArrSet (toFullHdr c s') (denseExtraTags as) (toArrVals s') ⋆ c.pad) ⋆ R) m' := by
      simpa only [denseExtraTags, sep_assoc] using hm'
    rwa [ha2] at hm2
  exact sep_mono_mid (fun _ h2 =>
    ⟨s_ex, rfl, rfl, hlen_ex,
      by rw [htl]; exact hlen'.core_ok.tmp_len_le,
      by rw [hmc]; exact hlen'.core_ok.min_clr_len_le,
      by rw [hel]; exact hel', hP', h2⟩) hm1

private theorem fullLitMarksClear_of_extra {c : FullCfg} {as : List ArrayFieldTag}
    {s_ex s : FullState} (hmrk : .mark ∉ as) (hlm : .lit_mark ∉ as)
    (hout : ∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a)
    (hclear : FullLitMarksClear c s_ex) : FullLitMarksClear c s := by
  have h1 : s.core.mrk = s_ex.core.mrk := hout .mark hmrk
  have h2 : s.core.lit_mark = s_ex.core.lit_mark := hout .lit_mark hlm
  exact ⟨fun v hv => by rw [h1]; exact hclear.1 v hv, fun l hl => by rw [h2]; exact hclear.2 l hl⟩

private theorem fullArenaVarsNodup_of_perm {s s' : FullState}
    (hperm : FullArenaPermEq s.core s'.core) (hnd : FullArenaVarsNodup s) :
    FullArenaVarsNodup s' := fun r hr hng => by
  change r ∈ fullArenaClauseRefsCore s'.core at hr
  rw [hperm.2.1] at hr
  obtain ⟨_, hg, hp⟩ := hperm.2.2 r hr
  have hng0 : fullArenaClauseGarb s r = false := by
    change fullArenaClauseGarbCore s.core r = false; rw [← hg]; exact hng
  exact (hp.map (· / 2)).nodup_iff.mpr (hnd r hr hng0)

private theorem fullDenseInvW_of_denseProp {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 s_ex s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c) (hel : s.scratch.extend_len ≤ c.extend_cap)
    (hin : ∀ a ∈ densePropArrs, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ densePropArrs, (toArrVals s) a = (toArrVals s_ex) a)
    (hte : s.core.trail_end = h.trail_end.toNat) (hcl : s.core.cur_level = h.cur_level.toNat)
    (hdm : h.dense_mode ≠ 0#64) (hdm_s : s.core.dense_mode = h.dense_mode)
    (hrefs0 : fullArenaClauseRefs s = fullArenaClauseRefs s0)
    (hP : DensePropPEx c s0 s_ex h)
    (hw : Level0WitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) :
    FullDenseInvW c F0 F_cur s := by
  obtain ⟨hclear, hll_ex, hft0, _⟩ := hP
  have hw_s : Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact level0WitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide)) hw
  have hft_eq : s.core.frame_trail = s_ex.core.frame_trail := hout .frame_trail (by decide)
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hw_leg := level0WitnessInv_to_legacy hlen hcl_hdr (by rw [hft_eq, hte]; exact hft0) hw_s
    (denseWatchLargeOk_of_dense_nz (by rw [hhdr]; exact hdm))
  have hnd_leg : FullArenaVarsNodup s := by
    obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, ← hal, hhdr]; exact hnd)
  have hll_leg : FullLastLearnedWf s := fun i hi => by
    have hll_eq : s.scratch.last_learned = s_ex.scratch.last_learned :=
      hout .last_learned (by decide)
    rw [hll_eq, hrefs0]; exact hll_ex i hi
  have hcl0 : s.core.cur_level = 0 := by rw [hcl, hw.cur_level_zero]; rfl
  exact ⟨hlen, hw_leg, fullLitMarksClear_of_extra (by decide) (by decide) hout hclear,
    hnd_leg, ⟨hll_leg, hel⟩, hcl0, by rw [hdm_s]; exact hdm⟩

private theorem fullDenseInvW_of_denseUnit {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 s_ex s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c) (hel : s.scratch.extend_len ≤ c.extend_cap)
    (hin : ∀ a ∈ denseUnitArrs, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ denseUnitArrs, (toArrVals s) a = (toArrVals s_ex) a)
    (hcl : s.core.cur_level = h.cur_level.toNat) (hl0 : h.cur_level = 0#64)
    (hdm : h.dense_mode ≠ 0#64) (hdm_s : s.core.dense_mode = h.dense_mode)
    (hrefs0 : fullArenaClauseRefs s = fullArenaClauseRefs s0)
    (hP : DenseUnitPEx c s0 s_ex h)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) :
    FullDenseInvW c F0 F_cur s := by
  obtain ⟨hclear, hll_ex, _⟩ := hP
  have hw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hw_leg := coreWitnessInv_to_legacy hlen hcl_hdr
    (by rw [hhdr]; exact frameDecOk_of_level0 hl0) hw_s
    (denseWatchLargeOk_of_dense_nz (by rw [hhdr]; exact hdm))
  have hnd_leg : FullArenaVarsNodup s := by
    obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, ← hal, hhdr]; exact hnd)
  have hll_leg : FullLastLearnedWf s := fun i hi => by
    have hll_eq : s.scratch.last_learned = s_ex.scratch.last_learned :=
      hout .last_learned (by decide)
    rw [hll_eq, hrefs0]; exact hll_ex i hi
  have hcl0 : s.core.cur_level = 0 := by rw [hcl, hl0]; rfl
  exact ⟨hlen, hw_leg, fullLitMarksClear_of_extra (by decide) (by decide) hout hclear,
    hnd_leg, ⟨hll_leg, hel⟩, hcl0, by rw [hdm_s]; exact hdm⟩

private theorem fullWitnessInv_of_resume {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s_ex s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ resumeSparseArrs, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ resumeSparseArrs, (toArrVals s) a = (toArrVals s_ex) a)
    (hte : s.core.trail_end = h.trail_end.toNat) (hcl : s.core.cur_level = h.cur_level.toNat)
    (hft0 : (s_ex.core.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat)
    (hw : Level0WitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs) :
    FullWitnessInv c F0 F_cur s.core := by
  have hw_s : Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact level0WitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide)) hw
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hft_eq : s.core.frame_trail = s_ex.core.frame_trail := hout .frame_trail (by decide)
  exact level0WitnessInv_to_legacy hlen (by rw [hhdr, hcl]) (by rw [hft_eq, hte]; exact hft0)
    hw_s hwat_s

private theorem fullWitnessInv_of_enter {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s_ex s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ enterDenseArrs, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ enterDenseArrs, (toArrVals s) a = (toArrVals s_ex) a)
    (hcl : s.core.cur_level = h.cur_level.toNat)
    (hfd : FrameDecOk h s_ex.core.frame_dec) (hw : CoreWitnessInv F0 F_cur h vs)
    (hwat : DenseWatchLargeOk h vs) :
    FullWitnessInv c F0 F_cur s.core := by
  have hw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hfd_eq : s.core.frame_dec = s_ex.core.frame_dec := hout .frame_dec (by decide)
  exact coreWitnessInv_to_legacy hlen (by rw [hhdr, hcl]) (by rw [hhdr, hfd_eq]; exact hfd)
    hw_s hwat_s

private theorem enterDensePEx_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core)
    (hclear : FullLitMarksClear c s) : EnterDensePEx c s (toFullHdr c s) := by
  have hb := denseHdrBounds_of_legacy hlen
  exact ⟨hclear, frameDecOk_of_legacy hlen hw, hb.trail_end_le, hb.propagated_le⟩

/-! ## 3. Framed Callee Adapters (All `15` Upstream & Internal Callees) -/

/-- Generic `push_watch*` adapter (`kissat_push_watch_impl` & `kissat_push_watch`). -/
public theorem adapt_pushWatch {Γ : Env} (fn : String) (c : FullCfg) (as : List ArrayFieldTag)
    (hnd : as.Nodup) (hmin : .min_stk ∉ as) (hsub : [.watch_vec, .watch_stk, .wsort] ⊆ as)
    (P_ex : FullState → FullHdr → Prop)
    (hP_te : ∀ s_ex h, P_ex s_ex h →
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat)
    (hP_w : ∀ s_ex h wl wu, P_ex s_ex h → P_ex s_ex ((h.set_wlen wl).set_wusable wu))
    (hPush : Γ.Has fn fullWatchPushSpec) :
    Γ.Has fn (pushWatchSpecWith as (denseExtraFrame c as P_ex)) := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hac, hwc, hcv, hal, hwl, hlen, hlay, hc1, hc2, hm, hQ⟩
  have hte_pr : h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat := by
    rw [sep_iff] at hm; rcases hm with ⟨m123, _, _, _, hm123, _⟩
    rw [sep_iff] at hm123; rcases hm123 with ⟨_, m3, _, _, _, ⟨s_ex, _, _, _, _, _, _, hP, _⟩⟩
    exact hP_te s_ex h hP
  have hb : DenseHdrBounds h := ⟨hmv, hac, hwc, hcv, hal, hwl, hte_pr.1, hte_pr.2⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, hwl_s, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense hnd hmin hb hlen hm
  have hlay_s : Proof.Spec.WatchStackLayout s.core := by
    have hwv : s.core.wvec = vs.watch_vec := hin .watch_vec (hsub (by decide))
    have hws : s.core.wstk = vs.watch_stk := hin .watch_stk (hsub (by decide))
    exact watchStackLayout_to_legacy (by rw [hcv_s, hwl_s, hwv, hws]; exact hlay)
  refine hPush (c.hdr, lit, w0, w1, cnt, ()) m Q X
    ⟨c, s, R, rfl, hlen_s, hlay_s, hc1, hc2, hm_f, ?_⟩
  intro ok wvec' wstk' wlen' wu' wsort' m' s' hlen' hlay' hoth honT honF hm'
  let wlen'_bv := BitVec.ofNat 64 wlen'
  have hwlen'_n : wlen'_bv.toNat = wlen' := by
    have := c.hwcap; unfold dimacsBound at this
    have hwle : wlen' ≤ c.wcap := hlen'.core_ok.wlen_le
    exact ofNat64_toNat_of_lt (by omega)
  have hhdr' : toFullHdr c s' = (h.set_wlen wlen'_bv).set_wusable wu' := by
    rw [← hhdr]; cases s; rfl
  obtain ⟨hmv_c, _, hwc_c, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s'
  have hmv_eq : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hwc_eq : h.wcap.toNat = c.wcap := by rw [← hhdr]; exact hwc_c
  have hwv_eq : s.core.wvec = vs.watch_vec := hin .watch_vec (hsub (by decide))
  have hws_eq : s.core.wstk = vs.watch_stk := hin .watch_stk (hsub (by decide))
  have hpost : PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt ok wlen'_bv
      wvec' wstk' wsort' := by
    refine ⟨by rw [hwlen'_n, hwc_eq]; exact hlen'.core_ok.wlen_le,
      hlen'.core_ok.wvec_len.trans (by rw [hmv_eq]),
      hlen'.core_ok.wstk_len_arr.trans hwc_eq.symm,
      hlen'.scratch_ok.wsort_len.trans (by rw [hmv_eq]),
      by rw [← hcv_s, hwlen'_n]; exact watchStackLayout_of_legacy hlay',
      fun l hl hne => by
        have h0 := hoth l (hcv_s.symm ▸ hl) hne
        simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
          fullWatchOffCore, fullWatchSizeCore, s', hwv_eq, hws_eq] using h0,
      fun ht => by
        have h0 := honT ht
        simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
          fullWatchOffCore, fullWatchSizeCore, s', hcv_s, hwv_eq, hws_eq] using h0,
      fun hf hl => by
        have h0 := (honF hf).1 (hcv_s.symm ▸ hl)
        simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
          fullWatchOffCore, fullWatchSizeCore, s', hwv_eq, hws_eq] using h0⟩
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hin' : ∀ a ∈ as, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact hin _ ha
  have hout' : ∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    cases a <;> first | exact absurd (hsub (by decide)) ha | exact hout _ ha
  have hm_open := open_dense_with hnd hlen' hel_le hlen_ex hin' hout'
    (by rw [hhdr']; exact hP_w s_ex h wlen'_bv wu' hP) hm'
  rw [hhdr'] at hm_open
  exact hQ ok wlen'_bv wu' wvec' wstk' wsort' m' hpost hm_open

public theorem adapt_assignAtLevel {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith (densePropFrame c s0)) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlit, hte_lt, hval0, halvl, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, _, _, hte_s, _, _, _, _, _, _, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense densePropArrs_nodup (by decide) hb hlen hm
  have hva_eq : s.core.vals = vs.values := hin .values (by decide)
  have hcond : ¬ (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    have hcv_le := hlen_s.core_ok.cur_vars_le
    rw [hcv_s, hte_s, hva_eq]
    rintro (h1 | h2 | h3)
    · omega
    · omega
    · exact h3 hval0
  refine hAssign (c.hdr, lit, rsn, alvl, ()) m Q X ⟨c, s, R, rfl, hlen_s, hm_f, ?_⟩
  rw [ite_eq_right (fun hc => absurd hc hcond)]; subst halvl; dsimp only
  intro flags' unass' phases' m' hfl_len hph_len hm'
  let s' : FullState :=
    { s with
      core :=
        { s.core with
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags', lvl := s.core.lvl.set (lit.toNat / 2) 0#32
          rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
          trl := s.core.trl.set s.core.trail_end lit
          trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          trail_end := s.core.trail_end + 1
          unassigned := unass', unflushed := s.core.unflushed + 1#64 }
      scratch := { s.scratch with phases := phases' } }
  have hte_inc : BitVec.ofNat 64 (s.core.trail_end + 1) = h.trail_end + 1#64 := by
    rw [← hhdr]; change BitVec.ofNat 64 (s.core.trail_end + 1) =
      BitVec.ofNat 64 s.core.trail_end + 1#64
    exact BitVec.ofNat_add _ 1
  have hhdr' : toFullHdr c s' =
      ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
        (h.unflushed + 1#64) := by
    rw [← hte_inc, ← hhdr]; cases s; rfl
  have hlen' : s'.LengthsOk c :=
    { core_ok :=
        { hlen_s.core_ok with
          vals_len := by simp [s', hlen_s.core_ok.vals_len]
          flags_len := hfl_len
          lvl_len := by simp [s', hlen_s.core_ok.lvl_len]
          rsns_len := by simp [s', hlen_s.core_ok.rsns_len]
          trl_len := by simp [s', hlen_s.core_ok.trl_len]
          trail_pos_len := by simp [s', hlen_s.core_ok.trail_pos_len]
          trail_end_le := by change s.core.trail_end + 1 ≤ s.core.cur_vars; rw [hcv_s, hte_s]; omega
          propagated_le := by
            change s.core.propagated ≤ s.core.trail_end + 1
            have := hlen_s.core_ok.propagated_le; omega }
      scratch_ok := { hlen_s.scratch_ok with phases_len := hph_len } }
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    rw [← hhdr]; exact (hdr_cap_toNat_eqs c s).1
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags', level := vs.level.set (lit.toNat / 2) 0#32
      reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
      phases := phases' }
  have hin' : ∀ a ∈ densePropArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a with
    | values =>
      have h1 : s.core.vals = vs.values := hin .values (by decide)
      change (s.core.vals.set _ _).set _ _ = (vs.values.set _ _).set _ _; rw [h1]
    | flags => rfl
    | level =>
      have h1 : s.core.lvl = vs.level := hin .level (by decide)
      change s.core.lvl.set _ _ = vs.level.set _ _; rw [h1]
    | reason =>
      have h1 : s.core.rsns = vs.reason := hin .reason (by decide)
      change s.core.rsns.set _ _ = vs.reason.set _ _; rw [h1]
    | trail =>
      have h1 : s.core.trl = vs.trail := hin .trail (by decide)
      change s.core.trl.set _ _ = vs.trail.set _ _; rw [h1, hte_s]
    | trail_pos =>
      have h1 : s.core.trail_pos = vs.trail_pos := hin .trail_pos (by decide)
      change s.core.trail_pos.set _ _ = vs.trail_pos.set _ _; rw [h1, hte_s]
    | watch_vec => exact hin .watch_vec (by decide)
    | arena => exact hin .arena (by decide)
    | watch_stk => exact hin .watch_stk (by decide)
    | phases => rfl
    | _ => exact absurd ha (by decide)
  have hout' : ∀ a ∉ densePropArrs, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | exact hout _ ha
  have hte'_n : (toFullHdr c s').trail_end.toNat = s.core.trail_end + 1 := by
    have := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1; exact this
  have hP' : DensePropPEx c s0 s_ex (toFullHdr c s') := by
    refine ⟨hP.1, hP.2.1, ?_, hP.2.2.2⟩
    have := hP.2.2.1; rw [hte'_n, hte_s]; omega
  have hm_open := open_dense_with densePropArrs_nodup hlen' hel_le hlen_ex hin' hout' hP' hm'
  rw [hhdr'] at hm_open
  exact hQ flags' phases' unass' (h.unflushed + 1#64) m' (hfl_len.trans hmv_eq.symm)
    (hph_len.trans hmv_eq.symm) hm_open

public theorem adapt_densePropLit {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hLit : Γ.Has "kissat_dense_propagate_literal" Spec.fullDensePropLitSpec) :
    Γ.Has "kissat_dense_propagate_literal"
      (densePropLitCallSpecWith (DenseArenaRefsPre s0) DensePropCallPFr (densePropFrame c s0)) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hpre, hb, hlen, hw, hnd, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, _, hte_s, _, _, _, hcl_s, _, hfl_s, hdm_s, hinc_s, _, _, _, _, hm_f⟩ :=
    reconstruct_dense densePropArrs_nodup (by decide) hb hlen hm
  have hrefs0 : fullArenaClauseRefs s = fullArenaClauseRefs s0 := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    change fullArenaClauseRefsCore s.core = _
    rw [← arenaClauseRefs_eq_legacy, har, hal_s]; exact hpre
  have hd_s := fullDenseInvW_of_denseProp hhdr hlen_s hel_le hin hout hte_s hcl_s hdm hdm_s
    hrefs0 hP hw hnd
  refine hLit (c.hdr, lit, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hd_s, hm_f, ?_⟩
  intro ok s' m' hd' hcv' hfl' hpr' hte' hrep' hal' htmp' hrefs' htm' htr' hsb' hw1' hw2' hgu'
    hnok hok hm'
  obtain ⟨hlen', hw', hclear', hnd', ⟨hll', hel'⟩, hcl0', hdm'⟩ := hd'
  obtain ⟨hcv_n, hal_n, _, hte_n, hpr_n, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs_s0 : fullArenaClauseRefs s' = fullArenaClauseRefs s0 := hrefs'.trans hrefs0
  have hP' : DensePropPEx c s0 s' (toFullHdr c s') :=
    ⟨hclear', fun i hi => by rw [← hrefs_s0]; exact hll' i hi,
     by rw [hte_n]; exact hw'.frame_trail_lt 0 (Nat.zero_le _),
     hrep'.trans ((hout .repr (by decide)).trans hP.2.2.2.1),
     htmp'.trans ((hout .tmp_lits (by decide)).trans hP.2.2.2.2.1),
     htm'.trans ((hout .tarjan_mark (by decide)).trans hP.2.2.2.2.2.1),
     htr'.trans ((hout .tarjan_reach (by decide)).trans hP.2.2.2.2.2.2.1),
     hsb'.trans ((hout .scratch_buf (by decide)).trans hP.2.2.2.2.2.2.2.1),
     hw1'.trans ((hout .work_stk1 (by decide)).trans hP.2.2.2.2.2.2.2.2.1),
     hw2'.trans ((hout .work_stk2 (by decide)).trans hP.2.2.2.2.2.2.2.2.2.1),
     hgu'.trans ((hout .glue_used (by decide)).trans hP.2.2.2.2.2.2.2.2.2.2)⟩
  have hpfr : DensePropCallPFr h (toFullHdr c s') vs (toArrVals s') :=
    ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; simp [toFullHdr, hcv'],
     by rw [← hhdr]; simp [toFullHdr, hal'], by rw [← hfl_s]; exact hfl', fun _ => hdm',
     by change arenaClauseRefs s'.core.arena (toFullHdr c s').arena_len.toNat = _
        rw [hal_n, arenaClauseRefs_eq_legacy]; exact hrefs_s0.trans hpre.symm⟩
  refine hQ ok (toFullHdr c s') (toArrVals s') m' hpfr (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) (level0WitnessInv_of_legacy hlen' hw' hcl0')
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [← hhdr]; simp [toFullHdr, hpr'])
    (by rw [hte_n, ← hte_s]; exact hte') hnok (fun ht => by rw [← hinc_s]; exact hok ht)
    (open_dense densePropArrs_nodup hlen' hel' hP' hm')

public theorem adapt_assignUnit {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hAdd : Γ.Has "kissat_assign_unit" fullAddUnitSpec) :
    Γ.Has "kissat_assign_unit" (assignUnitSpecWith (denseUnitFrame c s0)) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hl0, hdm, hlit, hent, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, hwl_s, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense denseUnitArrs_nodup (by decide) hb hlen hm
  have hw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw
  have hw_leg := coreWitnessInv_to_legacy hlen_s (by rw [hhdr, hcl_s])
    (by rw [hhdr]; exact frameDecOk_of_level0 hl0) hw_s
    (denseWatchLargeOk_of_dense_nz (by rw [hhdr]; exact hdm))
  refine hAdd (c.hdr, lit, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s,
    ⟨s.core.oom, fun _ => rfl, hw_leg⟩, fun _ => hent, hm_f, ?_⟩
  intro ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc'
    phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' m' s' hlen' ⟨oom0', _, hw'⟩ _ hcl0' hnok _ hm'
  let s'_oom : FullState := { s' with core := { s'.core with oom := oom0' } }
  have hlen'_oom : s'_oom.LengthsOk c :=
    { core_ok := { hlen'.core_ok with cur_vars_ge := hlen'.core_ok.cur_vars_ge }
      scratch_ok := hlen'.scratch_ok }
  have hcw'_oom := coreWitnessInv_of_legacy hlen'_oom hw'
  have hcw' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') :=
    { ext_sound := hcw'_oom.ext_sound, inconsistent_sound := hcw'_oom.inconsistent_sound
      arena := hcw'_oom.arena, watches := hcw'_oom.watches
      cur_level_le := hcw'_oom.cur_level_le, trail_lits_lt := hcw'_oom.trail_lits_lt
      trail_vars_nodup := hcw'_oom.trail_vars_nodup, vals_domain := hcw'_oom.vals_domain
      vals_true_iff := hcw'_oom.vals_true_iff, vals_false_iff := hcw'_oom.vals_false_iff
      lvl_le := hcw'_oom.lvl_le, dec_earliest := hcw'_oom.dec_earliest
      levels_inhabited := hcw'_oom.levels_inhabited, level0_sound := hcw'_oom.level0_sound
      trail_pos_inv := hcw'_oom.trail_pos_inv, level0_rsn_none := hcw'_oom.level0_rsn_none
      frame_trail_lt := hcw'_oom.frame_trail_lt, frame_trail_mono := hcw'_oom.frame_trail_mono
      frame_trail_before_lt := hcw'_oom.frame_trail_before_lt
      reason_inv := hcw'_oom.reason_inv, reason_lit_mem := hcw'_oom.reason_lit_mem
      srch_ok := hcw'_oom.srch_ok }
  have hhdr_fr : DenseHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdp_fr : DensePropFrame h (toFullHdr c s') vs (toArrVals s') :=
    ⟨hhdr_fr, by rw [← hhdr]; rfl, by rw [← hhdr]; rfl, by rw [← hhdr]; rfl, by rw [← hhdr]; rfl,
     hin .watch_vec (by decide), hin .watch_stk (by decide),
     by have har : s'.core.arena = vs.arena := hin .arena (by decide)
        change arenaClauseRefs s'.core.arena (toFullHdr c s').arena_len.toNat = _
        rw [har, ← hhdr]; rfl⟩
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := denseUnitArrs) (by decide) (by decide) hout hP.1
  have hP' : DenseUnitPEx c s0 s' (toFullHdr c s') :=
    ⟨⟨hclear_s.1, hclear_s.2⟩,
     fun i hi => by
       have : s'.scratch.last_learned = s_ex.scratch.last_learned := hout .last_learned (by decide)
       rw [this]; exact hP.2.1 i hi,
     (hout .tarjan_mark (by decide)).trans hP.2.2.1,
     (hout .red_refs (by decide)).trans hP.2.2.2.1,
     (hout .scratch_buf (by decide)).trans hP.2.2.2.2.1,
     (hout .work_stk1 (by decide)).trans hP.2.2.2.2.2.1,
     (hout .work_stk2 (by decide)).trans hP.2.2.2.2.2.2.1,
     (hout .sim_sig (by decide)).trans hP.2.2.2.2.2.2.2⟩
  refine hQ ok (toFullHdr c s') (toArrVals s') m' hdp_fr (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) hcw'
    (by simp [toFullHdr, s', hcl0']) (hin .arena (by decide))
    (fun h => hnok (by rw [hcv_s]; exact hlit) h)
    (open_dense denseUnitArrs_nodup hlen' hel_le hP' hm')

public theorem adapt_densePropUnit {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hUnit : Γ.Has "kissat_dense_propagate_unit" Spec.fullDensePropUnitSpec) :
    Γ.Has "kissat_dense_propagate_unit"
      (densePropUnitCallSpecWith (DenseArenaRefsPre s0) DensePropCallPFr
        (denseUnitFrame c s0)) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hpre, hb, hlen, hw, hnd, hl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, _, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense denseUnitArrs_nodup (by decide) hb hlen hm
  have hrefs0 : fullArenaClauseRefs s = fullArenaClauseRefs s0 := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    change fullArenaClauseRefsCore s.core = _
    rw [← arenaClauseRefs_eq_legacy, har, hal_s]; exact hpre
  have hd_s := fullDenseInvW_of_denseUnit hhdr hlen_s hel_le hin hout hcl_s hl0 hdm hdm_s
    hrefs0 hP hw hnd
  refine hUnit (c.hdr, lit, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hd_s, hm_f, ?_⟩
  intro ok s' m' hd' hcv' hal' hfl' hrefs' htm' hrr' hsb' hw1' hw2' hss' hnok hm'
  obtain ⟨hlen', hw', hclear', hnd', ⟨hll', hel'⟩, hcl0', hdm'⟩ := hd'
  obtain ⟨_, hal_n, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs_s0 : fullArenaClauseRefs s' = fullArenaClauseRefs s0 := hrefs'.trans hrefs0
  have hP' : DenseUnitPEx c s0 s' (toFullHdr c s') :=
    ⟨hclear', fun i hi => by rw [← hrefs_s0]; exact hll' i hi,
     htm'.trans ((hout .tarjan_mark (by decide)).trans hP.2.2.1),
     hrr'.trans ((hout .red_refs (by decide)).trans hP.2.2.2.1),
     hsb'.trans ((hout .scratch_buf (by decide)).trans hP.2.2.2.2.1),
     hw1'.trans ((hout .work_stk1 (by decide)).trans hP.2.2.2.2.2.1),
     hw2'.trans ((hout .work_stk2 (by decide)).trans hP.2.2.2.2.2.2.1),
     hss'.trans ((hout .sim_sig (by decide)).trans hP.2.2.2.2.2.2.2)⟩
  have hpfr : DensePropCallPFr h (toFullHdr c s') vs (toArrVals s') :=
    ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; simp [toFullHdr, hcv'],
     by rw [← hhdr]; simp [toFullHdr, hal'], by rw [← hfl_s]; exact hfl', fun _ => hdm',
     by change arenaClauseRefs s'.core.arena (toFullHdr c s').arena_len.toNat = _
        rw [hal_n, arenaClauseRefs_eq_legacy]; exact hrefs_s0.trans hpre.symm⟩
  refine hQ ok (toFullHdr c s') (toArrVals s') m' hpfr (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) (coreWitnessInv_of_legacy hlen' hw')
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by simp [toFullHdr, hcl0']) hnok (open_dense denseUnitArrs_nodup hlen' hel' hP' hm')

public theorem adapt_sparseCollectL0 {Γ : Env} (c : FullCfg)
    (hCol : Γ.Has "kissat_sparse_collect" Collect.Spec.step13ArenaSweepSpec) :
    Γ.Has "kissat_sparse_collect"
      (sparseCollectL0SpecWith false ResumeSparseHFr (resumeSparseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, _, hlen, hw, hw_src, hnd, _, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, hwl_s, hte_s, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense resumeSparseArrs_nodup (by decide) hb hlen hm
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hw.cur_level_zero]; rfl
  have hex_leg : ∃ dm0 oom0 : BitVec 64,
      (0 < s.core.cur_level → dm0 = 0#64 ∧ oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with dense_mode := dm0, oom := oom0 } := by
    rcases hw_src with hwat | hdw
    · refine ⟨s.core.dense_mode, s.core.oom, fun hpos => by omega, ?_⟩
      simpa using fullWitnessInv_of_resume hhdr hlen_s hin hout hte_s hcl_s hP.2 hw hwat
    · let s1 : FullState := { s with core := { s.core with dense_mode := 1#64, oom := 1#64 } }
      have hlen1 : s1.LengthsOk c :=
        { core_ok := { hlen_s.core_ok with cur_vars_ge := hlen_s.core_ok.cur_vars_ge }
          scratch_ok := hlen_s.scratch_ok }
      have hw_s : Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
        rw [hhdr]
        exact level0WitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
          (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
          (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide)) hw
      have har_s : s.core.arena = vs.arena := hin .arena (by decide)
      have hwv_s : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
      have hws_s : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
      have hdw_s : Spec.Dense.DenseWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
          s.core.arena s.core.wvec s.core.wstk := by
        simpa [hcv_s, hal_s, hwl_s, har_s, hwv_s, hws_s] using hdw
      have hmw1 : Spec.Dense.ModeWatchesInv F_cur (toFullHdr c s1).cur_vars.toNat
          (toFullHdr c s1).arena_len.toNat (toFullHdr c s1).wlen.toNat
          (toFullHdr c s1).dense_mode (toArrVals s1).arena (toArrVals s1).watch_vec
          (toArrVals s1).watch_stk := by
        obtain ⟨hcv1, hal1, hwl1, _, _, _, _⟩ := hdr_cur_toNat_eqs c s1 hlen1
        unfold Spec.Dense.ModeWatchesInv
        change if (1#64 : BitVec 64) = 0#64 then _ else _
        simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
        rw [hcv1, hal1, hwl1]
        exact hdw_s
      have hw1 : Level0WitnessInv F0 F_cur (toFullHdr c s1) (toArrVals s1) :=
        { cur_level_zero := hw_s.cur_level_zero, ext_sound := hw_s.ext_sound
          inconsistent_sound := hw_s.inconsistent_sound, arena := hw_s.arena
          watches := hmw1, trail_lits_lt := hw_s.trail_lits_lt
          trail_vars_nodup := hw_s.trail_vars_nodup, vals_domain := hw_s.vals_domain
          vals_true_iff := hw_s.vals_true_iff, vals_false_iff := hw_s.vals_false_iff
          lvl_zero := hw_s.lvl_zero, level0_sound := hw_s.level0_sound
          trail_pos_inv := hw_s.trail_pos_inv, level0_rsn_none := hw_s.level0_rsn_none
          srch_ok := hw_s.srch_ok }
      have hft_eq : s1.core.frame_trail = s_ex.core.frame_trail := hout .frame_trail (by decide)
      refine ⟨1#64, 1#64, fun hpos => by omega,
        level0WitnessInv_to_legacy hlen1 (by
            change (toFullHdr c s).cur_level.toNat = _; rw [hhdr, hcl_s])
          (by rw [hft_eq]; change s.core.trail_end = h.trail_end.toNat at hte_s; rw [hte_s]; exact
            hP.2)
          hw1 (denseWatchLargeOk_of_dense_nz (by simp [s1, toFullHdr]))⟩
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  refine hCol (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s, hex_leg, hnd_s,
    hdm_s.trans hdm, fun hpos => by omega, hm_f, ?_⟩
  intro r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen' wlen' wu'
    fred' ni' nr' nb' oom' sc' m' s' hlen' hr hext' _ _ hll' hw' hnd' _ _ hr1 hr2 _ hm'
  obtain ⟨_, hal_n, _, hte_n, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := resumeSparseArrs) (by decide) (by decide) hout hP.1
  have hP' : ResumeSparsePEx c s' (toFullHdr c s') :=
    ⟨⟨hclear_s.1, hclear_s.2⟩,
     by rw [hte_n]; exact hw'.frame_trail_lt 0 (Nat.zero_le _)⟩
  refine hQ r (toFullHdr c s') (toArrVals s') m' (by rw [← hhdr]; rfl)
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' (by decide))
    (level0WitnessInv_of_legacy hlen' hw' hcl0_s)
    (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    (hdm_s.trans hdm) hfl_s (fun hf => by cases hf) hr
    (fun h1 => by rw [hte_n, ← hte_s]; exact (hr1 h1).2) (fun h2 => (hr2 h2).2)
    (open_dense resumeSparseArrs_nodup hlen' (hext'.symm ▸ hel_le) hP' hm')

public theorem adapt_searchPropL0 {Γ : Env} (c : FullCfg)
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (searchPropagateL0SpecWith ResumeSparseHFr ResumeSparseExtRel (resumeSparseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, ext, vs, R, hm6g, hb, _, hlen, hw, hwat, hnd, hll, hdm, hm,
    hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, hte_s, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 resumeSparseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_resume hhdr hlen_s hin hout hte_s hcl_s hP.2 hw hwat
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hw.cur_level_zero]; rfl
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  have hll_s : FullLastLearnedWf s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har, hal_s, hll_eq]; exact hll)
  refine hProp (c.hdr, ()) m Q X ⟨c, F0, F_cur, ext, s, R, rfl, hm6g.cfg, hm6g.len, hlen_s,
    hw_leg, hnd_s, hdm_s.trans hdm, hm_f, ?_⟩
  intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk' wlen'
    wu' fuel' ctype' cref' c0' c1' oom' sc' m' s' hext' _ hlen' hw' hte' _ hperm' hpres' _ _ _ _
    hfl' hr _ hr1 _ _ hm'
  obtain ⟨_, hal_n, _, hte_n, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hnd' := fullArenaVarsNodup_of_perm hperm' hnd_s
  have hll' : FullLastLearnedWf s' := fun i hi => by
    change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
    rw [hpres'.1.1, hperm'.2.1]; exact hll_s i hi
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpres'.1.2]; exact hel_le
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := resumeSparseArrs) (by decide) (by decide) hout hP.1
  have hP' : ResumeSparsePEx c s' (toFullHdr c s') :=
    ⟨⟨hclear_s.1, hclear_s.2⟩,
     by rw [hte_n]; exact hw'.frame_trail_lt 0 (Nat.zero_le _)⟩
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m' ⟨hm6g.cfg, hext'⟩ trivial
    (by rw [← hhdr]; rfl) (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) (level0WitnessInv_of_legacy hlen' hw' hcl0_s)
    (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    (hdm_s.trans hdm) (by rw [hte_n, ← hte_s]; exact hte'.1)
    (by change fuel'.toNat ≤ _; rw [← hfl_s]; exact hfl') hr
    (fun h1 => level0_unsat_of_conflict_okW hw' hcl0_s (hr1 h1).2.2)
    (open_denseM6 resumeSparseArrs_nodup hlen' hel' hP' hm')

public theorem adapt_resumeSparseNosort {Γ : Env} (c : FullCfg)
    (hNosort : Γ.Has "kissat_resume_sparse_nosort" Spec.fullRebuildWatchesM6Spec) :
    Γ.Has "kissat_resume_sparse_nosort"
      (resumeSparseSpecWith false ResumeSparseHFr ResumeSparseExtRel (resumeSparseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g, hb, _, hlen, ⟨F_cur, hw⟩, hnd, hll, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, hte_s, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 resumeSparseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_resume hhdr hlen_s hin hout hte_s hcl_s hP.2 hw
    (denseWatchLargeOk_of_dense_nz hdm)
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hw.cur_level_zero]; rfl
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  have hll_s : FullLastLearnedWf s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har, hal_s, hll_eq]; exact hll)
  have hd_s : FullDenseInv c F0 s :=
    ⟨⟨hlen_s, F_cur, hw_leg⟩, fullLitMarksClear_of_extra (by decide) (by decide) hout hP.1,
     hnd_s, ⟨hll_s, hel_le⟩, hcl0_s, by rw [hdm_s]; exact hdm⟩
  refine hNosort (c.hdr, ()) m Q X ⟨c, F0, ext, s, R, rfl, hm6g.cfg, hm6g.len, hd_s, hm_f, ?_⟩
  intro r ext' s' m' ⟨hcfg', hext', hsp'⟩ hcl0' hfl' hr h20 hm'
  obtain ⟨F_cur', hlen', hw', hclear', hnd', ⟨hll', hel'⟩, hdm'⟩ := hsp'.exists_witness
  obtain ⟨_, hal_n, _, hte_n, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hP' : ResumeSparsePEx c s' (toFullHdr c s') :=
    ⟨hclear', by rw [hte_n]; exact hw'.frame_trail_lt 0 (Nat.zero_le _)⟩
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m' ⟨hcfg', hext'⟩ trivial
    (by rw [← hhdr]; rfl) (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) ⟨F_cur', level0WitnessInv_of_legacy hlen' hw' hcl0'⟩
    (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    hdm' (fun hf => by cases hf) (by change s'.core.fuel.toNat ≤ _; rw [← hfl_s]; exact hfl')
    hr h20 (open_denseM6 resumeSparseArrs_nodup hlen' hel' hP' hm')

public theorem adapt_sortBinWatches {Γ : Env} (c : FullCfg)
    (hSort : Γ.Has "kissat_sort_binary_watches" Watch.Spec.fullSortBinWatchesSpec) :
    Γ.Has "kissat_sort_binary_watches" (sortBinaryWatchesSpecWith (resumeSparseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, hte_s, _, _, _, hcl_s, _, _, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense resumeSparseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_resume hhdr hlen_s hin hout hte_s hcl_s hP.2 hw hwat
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hw.cur_level_zero]; rfl
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  have hll_s : FullLastLearnedWf s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har, hal_s, hll_eq]; exact hll)
  have hsp_s : FullSparseInvW c F0 F_cur s :=
    ⟨hlen_s, hw_leg, fullLitMarksClear_of_extra (by decide) (by decide) hout hP.1,
     hnd_s, ⟨hll_s, hel_le⟩, hdm_s.trans hdm⟩
  refine hSort (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hsp_s, hm_f, ?_⟩
  intro wstk' m' s' hwl' hsp' _ hm'
  have hhdr' : toFullHdr c s' = h := by rw [← hhdr]; cases s; rfl
  let vs' := { vs with watch_stk := wstk' }
  have hin' : ∀ a ∈ resumeSparseArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact hin _ ha
  have hout' : ∀ a ∉ resumeSparseArrs, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | exact hout _ ha
  have hm_open := open_dense_with resumeSparseArrs_nodup hsp'.1 hel_le hlen_ex hin' hout'
    (by rw [hhdr']; exact hP) hm'
  rw [hhdr'] at hm_open
  have hwc_eq : h.wcap.toNat = c.wcap := by rw [← hhdr]; exact (hdr_cap_toNat_eqs c s).2.2.1
  have hw'_l0 := level0WitnessInv_of_legacy hsp'.1 hsp'.2.1 hcl0_s
  have hwat' := denseWatchLargeOk_of_legacy hsp'.1 hsp'.2.1.bcp_ok
  rw [hhdr'] at hw'_l0 hwat'
  refine hQ wstk' m' (hwl'.trans hwc_eq.symm)
    (level0WitnessInv_congr_vals (hin' .values (by decide)).symm (hin' .level (by decide)).symm
      (hin' .reason (by decide)).symm (hin' .trail (by decide)).symm
      (hin' .trail_pos (by decide)).symm (hin' .watch_vec (by decide)).symm
      (hin' .arena (by decide)).symm rfl hw'_l0)
    (denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hin' .arena (by decide)).symm (hin' .watch_vec (by decide)).symm rfl) hm_open

public theorem adapt_backtrack {Γ : Env} (c : FullCfg)
    (hBt : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack" (backtrackSpecWith (enterDenseFrame c)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hwat, ht0, hcl_ne, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, _, _, _, _, _, _, hcl_s, _, _, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense enterDenseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_enter hhdr hlen_s hin hout hcl_s hP.2.1 hw hwat
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have := hw_leg.cur_level_le; have := hlen_s.core_ok.trail_end_le
    have := hlen_s.core_ok.cur_vars_le; omega
  have hcl_pos : 0 < s.core.cur_level := by
    cases hcl : s.core.cur_level with
    | zero => exact absurd (by rw [← hhdr]; simp [toFullHdr, hcl]) hcl_ne
    | succ _ => exact Nat.succ_pos _
  refine hBt (c.hdr, target_lvl, ()) m Q X ⟨c, s, R, rfl, hlen_s, hcl_lt,
    fun _ => by subst ht0; have := hw_leg.cur_level_le; have := hlen_s.core_ok.trail_end_le
                have := hlen_s.core_ok.cur_vars_le; omega,
    hw_leg.trail_lits_lt, hm_f, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' s' hlen' _ _ hcl_min hpres hsc _ _
    hw_bt _ hm'
  subst ht0
  have hcl0' : cl' = 0 := by simpa using hcl_min
  have hw' := hw_bt F0 F_cur hw_leg (Nat.zero_le _)
  obtain ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_eq⟩ := hsc
  have hhdr_fr : DenseHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; simp only [s', hsc_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := enterDenseArrs) (by decide) (by decide) hout hP.1
  have hclear' : FullLitMarksClear c s' := ⟨hclear_s.1, hclear_s.2⟩
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpres.1.2]; exact hel_le
  refine hQ (toFullHdr c s') (toArrVals s') m' hhdr_fr (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) (coreWitnessInv_of_legacy hlen' hw')
    (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by simp [toFullHdr, s', hcl0']) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (hin .arena (by decide))
    (by change sc'.last_learned = vs.last_learned; rw [hsc_eq]; exact hin .last_learned (by decide))
    (open_dense enterDenseArrs_nodup hlen' hel' (enterDensePEx_of_legacy hlen' hw' hclear') hm')

public theorem adapt_flushTrail {Γ : Env} (c : FullCfg)
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.Spec.flushTrailM6Spec) :
    Γ.Has "kissat_flush_trail"
      (flushTrailSpecWith EnterDenseHFr M6ExtW2aRelLegacy (enterDenseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, _, hlen, ⟨F_cur, hw⟩, hwat, hnd, hll, hl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 enterDenseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_enter hhdr hlen_s hin hout hcl_s hP.2.1 hw hwat
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  have hll_s : FullLastLearnedWf s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har, hal_s, hll_eq]; exact hll)
  have hm6_s : FullM6HdrInv c F0 ext s :=
    ⟨hm6g.cfg, hm6g.len, ⟨⟨hlen_s, F_cur, hw_leg⟩,
      fullLitMarksClear_of_extra (by decide) (by decide) hout hP.1,
      hnd_s, ⟨hll_s, hel_le⟩, hdm_s.trans hdm⟩⟩
  refine hFlush (c.hdr, ()) m Q X ⟨c, F0, ext, s, R, rfl, hm6_s, hm_f, ?_⟩
  intro r ext' s' m' hext' hw2a' ⟨hcfg', _, hsp'⟩ _ _ _ _ _ _ hcv' _ hfl' hcl0' _ _ _ hm'
  obtain ⟨F_cur', hlen', hw', hclear', hnd', ⟨hll', hel'⟩, hdm'⟩ := hsp'.exists_witness
  obtain ⟨_, hal_n, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hcl0'' : s'.core.cur_level = 0 := hcl0' hcl0_s
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m' ⟨hcfg', hext'⟩ hw2a'
    ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; simp [toFullHdr, hcv']⟩
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' (by decide))
    ⟨F_cur', coreWitnessInv_of_legacy hlen' hw'⟩
    (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    (by simp [toFullHdr, hcl0'']) hdm'
    (by change s'.core.fuel.toNat ≤ _; rw [← hfl_s]; exact hfl')
    (open_denseM6 enterDenseArrs_nodup hlen' hel' (enterDensePEx_of_legacy hlen' hw' hclear') hm')

public theorem adapt_sparseCollectCore {Γ : Env} (c : FullCfg)
    (hCol : Γ.Has "kissat_sparse_collect" Collect.Spec.step13ArenaSweepSpec) :
    Γ.Has "kissat_sparse_collect"
      (sparseCollectCoreSpecWith EnterDenseHFr (enterDenseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, _, hlen, hw, hw_src, hnd, _, hl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    hcv_s, hal_s, hwl_s, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense enterDenseArrs_nodup (by decide) hb hlen hm
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  have hex_leg : ∃ dm0 oom0 : BitVec 64,
      (0 < s.core.cur_level → dm0 = 0#64 ∧ oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with dense_mode := dm0, oom := oom0 } := by
    rcases hw_src with hwat | hdw
    · refine ⟨s.core.dense_mode, s.core.oom, fun hpos => by omega, ?_⟩
      simpa using fullWitnessInv_of_enter hhdr hlen_s hin hout hcl_s hP.2.1 hw hwat
    · let s1 : FullState := { s with core := { s.core with dense_mode := 1#64, oom := 1#64 } }
      have hlen1 : s1.LengthsOk c :=
        { core_ok := { hlen_s.core_ok with cur_vars_ge := hlen_s.core_ok.cur_vars_ge }
          scratch_ok := hlen_s.scratch_ok }
      have hw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
        rw [hhdr]
        exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
          (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
          (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
          (hin .watch_stk (by decide)) hw
      have har_s : s.core.arena = vs.arena := hin .arena (by decide)
      have hwv_s : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
      have hws_s : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
      have hdw_s : Spec.Dense.DenseWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
          s.core.arena s.core.wvec s.core.wstk := by
        simpa [hcv_s, hal_s, hwl_s, har_s, hwv_s, hws_s] using hdw
      have hmw1 : Spec.Dense.ModeWatchesInv F_cur (toFullHdr c s1).cur_vars.toNat
          (toFullHdr c s1).arena_len.toNat (toFullHdr c s1).wlen.toNat
          (toFullHdr c s1).dense_mode (toArrVals s1).arena (toArrVals s1).watch_vec
          (toArrVals s1).watch_stk := by
        obtain ⟨hcv1, hal1, hwl1, _, _, _, _⟩ := hdr_cur_toNat_eqs c s1 hlen1
        unfold Spec.Dense.ModeWatchesInv
        change if (1#64 : BitVec 64) = 0#64 then _ else _
        simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
        rw [hcv1, hal1, hwl1]
        exact hdw_s
      have hw1 : CoreWitnessInv F0 F_cur (toFullHdr c s1) (toArrVals s1) :=
        { ext_sound := hw_s.ext_sound, inconsistent_sound := hw_s.inconsistent_sound
          arena := hw_s.arena, watches := hmw1, cur_level_le := hw_s.cur_level_le
          trail_lits_lt := hw_s.trail_lits_lt, trail_vars_nodup := hw_s.trail_vars_nodup
          vals_domain := hw_s.vals_domain, vals_true_iff := hw_s.vals_true_iff
          vals_false_iff := hw_s.vals_false_iff, lvl_le := hw_s.lvl_le
          dec_earliest := hw_s.dec_earliest, levels_inhabited := hw_s.levels_inhabited
          level0_sound := hw_s.level0_sound, trail_pos_inv := hw_s.trail_pos_inv
          level0_rsn_none := hw_s.level0_rsn_none, frame_trail_lt := hw_s.frame_trail_lt
          frame_trail_mono := hw_s.frame_trail_mono
          frame_trail_before_lt := hw_s.frame_trail_before_lt, reason_inv := hw_s.reason_inv
          reason_lit_mem := hw_s.reason_lit_mem, srch_ok := hw_s.srch_ok }
      have hfd_eq : s1.core.frame_dec = s_ex.core.frame_dec := hout .frame_dec (by decide)
      refine ⟨1#64, 1#64, fun hpos => by omega,
        coreWitnessInv_to_legacy hlen1 (by
            change (toFullHdr c s).cur_level.toNat = _; rw [hhdr, hcl_s])
          (by change FrameDecOk (toFullHdr c s) s1.core.frame_dec; rw [hhdr, hfd_eq]; exact hP.2.1)
          hw1 (denseWatchLargeOk_of_dense_nz (by simp [s1, toFullHdr]))⟩
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  refine hCol (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s, hex_leg, hnd_s,
    hdm_s.trans hdm, fun hpos => by omega, hm_f, ?_⟩
  intro r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen' wlen' wu'
    fred' ni' nr' nb' oom' sc' m' s' hlen' hr hext' _ _ hll' hw' hnd' _ _ _ hr2 _ hm'
  obtain ⟨_, hal_n, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := enterDenseArrs) (by decide) (by decide) hout hP.1
  have hclear' : FullLitMarksClear c s' := ⟨hclear_s.1, hclear_s.2⟩
  refine hQ r (toFullHdr c s') (toArrVals s') m' ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; rfl⟩
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' (by decide))
    (coreWitnessInv_of_legacy hlen' hw') (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    (by simp [toFullHdr, s', hcl0_s]) (hdm_s.trans hdm) hfl_s hr (fun h2 => (hr2 h2).2)
    (open_dense enterDenseArrs_nodup hlen' (hext'.symm ▸ hel_le)
      (enterDensePEx_of_legacy hlen' hw' hclear') hm')

public theorem adapt_searchPropCore {Γ : Env} (c : FullCfg)
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (searchPropagateCoreSpecWith EnterDenseHFr M6ExtW2aRelLegacy (enterDenseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R, hm6g, hb, _, hlen, hw, hwat, hnd, hll, hl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 enterDenseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_enter hhdr hlen_s hin hout hcl_s hP.2.1 hw hwat
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  have hll_s : FullLastLearnedWf s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har, hal_s, hll_eq]; exact hll)
  refine hProp (c.hdr, ()) m Q X ⟨c, F0, F_cur, ext, s, R, rfl, hm6g.cfg, hm6g.len, hlen_s,
    hw_leg, hnd_s, hdm_s.trans hdm, hm_f, ?_⟩
  intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk' wlen'
    wu' fuel' ctype' cref' c0' c1' oom' sc' m' s' hext' hw2a' hlen' hw' _ _ hperm' hpres' _ _ _ _
    hfl' hr _ hr1 _ _ hm'
  obtain ⟨_, hal_n, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hnd' := fullArenaVarsNodup_of_perm hperm' hnd_s
  have hll' : FullLastLearnedWf s' := fun i hi => by
    change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
    rw [hpres'.1.1, hperm'.2.1]; exact hll_s i hi
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpres'.1.2]; exact hel_le
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := enterDenseArrs) (by decide) (by decide) hout hP.1
  have hclear' : FullLitMarksClear c s' := ⟨hclear_s.1, hclear_s.2⟩
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m' ⟨hm6g.cfg, hext'⟩ hw2a'
    ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; rfl⟩
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' (by decide))
    (coreWitnessInv_of_legacy hlen' hw') (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    (by simp [toFullHdr, s', hcl0_s]) (hdm_s.trans hdm)
    (by change fuel'.toNat ≤ _; rw [← hfl_s]; exact hfl') hr
    (fun h1 => level0_unsat_of_conflict_okW hw' hcl0_s (hr1 h1).2.2)
    (open_denseM6 enterDenseArrs_nodup hlen' hel' (enterDensePEx_of_legacy hlen' hw' hclear') hm')

public theorem adapt_flushBinWatches {Γ : Env} (c : FullCfg)
    (hSweep : Γ.Has "kissat_flush_binary_watches" fullSweepBinsSpec) :
    Γ.Has "kissat_flush_binary_watches" (flushBinaryWatchesSpecWith (enterDenseFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hwat, hl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, _, _, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense enterDenseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_enter hhdr hlen_s hin hout hcl_s hP.2.1 hw hwat
  refine hSweep (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s, hw_leg, hm_f, ?_⟩
  intro wvec' wstk' wlen' wu' nb' wsort' m' s' hlen' _ hdw' hw' hm'
  obtain ⟨hcv_n, hal_n, hwl_n, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hhdr_fr : DenseHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hclear_s : FullLitMarksClear c s :=
    fullLitMarksClear_of_extra (as := enterDenseArrs) (by decide) (by decide) hout hP.1
  have hclear' : FullLitMarksClear c s' := ⟨hclear_s.1, hclear_s.2⟩
  refine hQ (toFullHdr c s') (toArrVals s') m' hhdr_fr (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' (by decide)) (coreWitnessInv_of_legacy hlen' hw')
    (by rw [hcv_n, hal_n, hwl_n]; exact denseWatchesInv_of_legacy hdw')
    (by change (toFullHdr c s).cur_level = 0#64; rw [hhdr]; exact hl0)
    (hdm_s.trans hdm) hfl_s (by rw [← hhdr]; rfl)
    (hin .arena (by decide)) (hin .last_learned (by decide))
    (open_dense enterDenseArrs_nodup hlen' hel_le (enterDensePEx_of_legacy hlen' hw' hclear') hm')

public theorem adapt_enterDenseEx {Γ : Env} (c : FullCfg)
    (hEx : Γ.Has "kissat_enter_dense_mode_extended" Spec.fullEnterDenseExM6Spec) :
    Γ.Has "kissat_enter_dense_mode_extended"
      (enterDenseExSpecWith EnterDenseHFr M6ExtW2aRelLegacy (enterDenseFrame c)) := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, _, hlen, ⟨F_cur, hw⟩, hwat, hnd, hll, hoom, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout,
    _, hal_s, _, _, _, _, _, hcl_s, _, hfl_s, hdm_s, _, hoom_s, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 enterDenseArrs_nodup (by decide) hb hlen hm
  have hw_leg := fullWitnessInv_of_enter hhdr hlen_s hin hout hcl_s hP.2.1 hw hwat
  have hnd_s : FullArenaVarsNodup s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har, hal_s]; exact hnd)
  have hll_s : FullLastLearnedWf s := by
    have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har, hal_s, hll_eq]; exact hll)
  refine hEx (c.hdr, cl, ()) m Q X ⟨c, F0, ext, s, R, rfl, hm6g.cfg, hm6g.len, hlen_s,
    ⟨hlen_s, F_cur, hw_leg⟩, fullLitMarksClear_of_extra (by decide) (by decide) hout hP.1,
    hnd_s, ⟨hll_s, hel_le⟩, fun hdm => hoom_s.trans (hoom (hdm_s.symm ▸ hdm)), hm_f, ?_⟩
  intro ok ext' s' m' hcfg' hext' hw2a' hlen' hclear' hnd' ⟨hll', hel'⟩ hcv' hfl' honT honF hm'
  obtain ⟨_, hal_n, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hcore_cl0 : (∃ F_cur', FullWitnessInv c F0 F_cur' s'.core) ∧ s'.core.cur_level = 0 := by
    cases ok with
    | true =>
      have hd' := (honT rfl).1
      exact ⟨hd'.1.witness, hd'.2.2.2.2.1⟩
    | false =>
      obtain ⟨hsp', hcl0'⟩ := honF rfl
      exact ⟨hsp'.1.witness, hcl0'⟩
  obtain ⟨⟨F_cur', hw'⟩, hcl0'⟩ := hcore_cl0
  refine hQ ok (toFullHdr c s') ext' (toArrVals s') m' ⟨hcfg', hext'⟩ hw2a'
    ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; simp [toFullHdr, hcv']⟩
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' (by decide))
    (by rw [hal_n]; exact arenaVarsNodup_of_legacy hnd')
    (by rw [hal_n]; exact lastLearnedWf_of_legacy hll')
    (by change s'.core.fuel.toNat ≤ _; rw [← hfl_s]; exact hfl')
    (by simp [toFullHdr, hcl0']) ⟨F_cur', coreWitnessInv_of_legacy hlen' hw'⟩
    (fun ht => (honT ht).1.2.2.2.2.2) (fun hf => (honF hf).1.2.2.2.2)
    (fun _ => denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (open_denseM6 enterDenseArrs_nodup hlen' hel' (enterDensePEx_of_legacy hlen' hw' hclear') hm')

/-! ## 4. Top-Level Legacy Entry/Exit Wrappers for `Proof.Dense.Cert` (`10` Functions) -/

/-- Legacy-to-FrameCalc contract adapter for `kissat_count_occurrences`. -/
public theorem countOccurrences_legacy_le :
    Spec.fullDenseOccCntSpec.Le Spec.Dense.countOccurrencesSpec := by
  rintro ⟨hp, lit, cap, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hlit, hm, hQ⟩
  have hok := occCountOk_of_legacy hlen hlay hlit
  have hm0 := hm
  rw [fullMem_carve_arrSet c s [.watch_vec, .watch_stk] (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  refine ⟨toFullHdr c s, (toArrVals s).watch_vec, (toArrVals s).watch_stk,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ [.watch_vec, .watch_stk]))
      (toArrVals s) ⋆ c.pad ⋆ R,
    hok, by simpa only [sep_assoc] using hm, fun r => hQ r⟩

public theorem legacy_watchLargeClauses_of_framed {Γ : Env}
    (hWp : ∀ c s0, ∀ a m Q X, watchLargeSpecWith (watchLargeFrame c s0) a m Q X →
      Func.wp Γ Src.Dense.kissat_watch_large_clauses_body a m Q X) :
    ∀ a m Q X, Spec.fullWatchLargeClausesSpec a m Q X →
      Func.wp Γ Src.Dense.kissat_watch_large_clauses_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hclear, hnd, ⟨hll, hel⟩, hpairs, hdm,
    hm, hQ⟩
  have hb := denseHdrBounds_of_legacy hlen
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hP0 : WatchLargePEx s s (toFullHdr c s) := ⟨rfl, hb.trail_end_le, hb.propagated_le⟩
  refine hWp c s (c.hdr, ()) m Q X ⟨toFullHdr c s, F_cur, toArrVals s, R,
    watchLargeOk_of_legacy hlen hdm,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw.arena,
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    by dsimp only [toArrVals]; rw [hal, hrefs]; exact hw.bcp_ok.srch_ok,
    by rw [hcv, hal, hwl]
       have hw_sp := hw.watches; unfold Proof.Spec.ModeWatchesInv at hw_sp
       simp only [hdm, ↓reduceIte] at hw_sp; exact watchesInv_of_legacy hw_sp,
    fun l hl => by
      dsimp only [toArrVals]
      rw [← watchLargePairs_eq_arena]
      simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
        fullWatchOffCore, fullWatchSizeCore] using hpairs l (hcv ▸ hl),
    open_dense watchLargeArrs_nodup hlen hel hP0 hm, ?_⟩
  intro oom' wlen' wu' ar' wvec' wstk' wsort' m' h' vs' hok' ha' hsrch' hw' hwat' hperm' hm'
  have hb' : DenseHdrBounds h' :=
    { hb with wlen_le := hok'.wlen_le }
  have hlen_vs' : ArrLensOk h' watchLargeArrs vs' := fun a ha => by
    cases a with
    | arena => exact hok'.ar_len
    | values => exact hok'.vals_len
    | level => exact hok'.lvl_len
    | watch_vec => exact hok'.wvec_len
    | watch_stk => exact hok'.wstk_len
    | wsort => exact hok'.wsort_len
    | _ => exact absurd ha (by decide)
  obtain ⟨s_ex, s', _, _, ⟨hs_ex, _, _⟩, hhdr', hlen', hel', hin', hout',
    hcv', hal', hwl', hte', _, _, _, hcl', hel_n', hfl', hdm', hinc', _, hdc', hdv', hpb',
    hm_out⟩ := reconstruct_dense watchLargeArrs_nodup (by decide) hb' hlen_vs' hm'
  rw [hs_ex] at hout'
  have hcv_eq : s'.core.cur_vars = s.core.cur_vars := hcv'.trans hcv
  have hal_eq : s'.core.arena_len = s.core.arena_len := hal'.trans hal
  have hcl_eq : s'.core.cur_level = s.core.cur_level :=
    hcl'.trans (hdr_cur_level_toNat hlen hw.cur_level_le)
  have hte_eq : s'.core.trail_end = s.core.trail_end :=
    hte'.trans (hdr_cur_toNat_eqs c s hlen).2.2.2.1
  have hel_eq : s'.scratch.extend_len = s.scratch.extend_len :=
    hel_n'.trans (hdr_extend_len_toNat hel)
  have hperm_leg : FullArenaPermEq s.core s'.core := by
    have har' : s'.core.arena = ar' := hin' .arena (by decide)
    exact arenaPermEq_to_legacy hal_eq (by rw [har', ← hal]; exact hperm')
  have ha_leg : FullArenaClausesInv c F_cur s'.core := by
    have har' : s'.core.arena = ar' := hin' .arena (by decide)
    exact arenaClausesInv_to_legacy (by rw [hcv_eq, hal_eq, har', ← hcv, ← hal]; exact ha')
  have hmw_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    have hdm0' : s'.core.dense_mode = 0#64 := hdm'.trans hdm
    have har' : s'.core.arena = ar' := hin' .arena (by decide)
    have hwv' : s'.core.wvec = wvec' := hin' .watch_vec (by decide)
    have hws' : s'.core.wstk = wstk' := hin' .watch_stk (by decide)
    unfold Proof.Spec.ModeWatchesInv; simp only [hdm0', ↓reduceIte]
    exact watchesInv_to_legacy
      (by rw [hcv_eq, hal_eq, hwl', har', hwv', hws', ← hcv, ← hal]; exact hw')
  have hbcp_leg : FullBcpInv s'.core := by
    have har' : s'.core.arena = ar' := hin' .arena (by decide)
    have hwv' : s'.core.wvec = wvec' := hin' .watch_vec (by decide)
    have hws' : s'.core.wstk = wstk' := hin' .watch_stk (by decide)
    have hdm_eq' : h'.dense_mode = s'.core.dense_mode := by
      have hh := congrArg FullHdr.dense_mode hhdr'
      exact hh.symm
    have hoom_eq' : s'.core.oom = oom' := by
      have hh := congrArg FullHdr.oom hhdr'
      exact hh
    have hrefs' := arenaClauseRefs_eq_legacy s'.core
    refine ⟨?_, fun hdm_s' l hl => ?_⟩
    · rw [← hrefs', hal_eq, har', ← hal]
      intro r hr hg
      unfold Spec.Arena.arenaLargeSrchOk at hsrch'
      unfold fullArenaClauseGarbCore fullArenaHdrCore at hg
      unfold fullArenaClauseSizeCore
      rw [har'] at hg ⊢
      exact hsrch' r hr hg
    · have hwp := hwat' (hdm_eq'.trans hdm_s') l (by rw [hcv, ← hcv_eq]; exact hl)
      rw [hal, ← hal_eq, hcv, ← hcv_eq, ← har', ← hoom_eq', hrefs', ← hws', ← hwv'] at hwp
      unfold Spec.Arena.arenaWatchLargePairsOk at hwp
      rw [← watchLargePairs_eq_arena] at hwp
      unfold WatchLargePairsOk fullArenaClauseGarbCore fullArenaHdrCore
      simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore]
        using hwp
  have hw_leg :=
    fullWitnessInv_of_arenaPermEq_watches hw ha_leg hmw_leg hbcp_leg hperm_leg hcv_eq hinc'
    hcl_eq hte_eq (hin' .values (by decide)) (hin' .level (by decide)) (hout' .reason (by decide))
    (hout' .trail (by decide)) (hout' .trail_pos (by decide)) (hout' .frame_trail (by decide))
    (hout' .frame_dec (by decide))
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have heq : s'.scratch.last_learned = s.scratch.last_learned := hout' .last_learned (by decide)
    change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
    rw [heq, hperm_leg.2.1]; exact hll i hi
  exact hQ s' m' hlen' hw_leg (fullLitMarksClear_of_extra (by decide) (by decide) hout' hclear)
    (fullArenaVarsNodup_of_perm hperm_leg hnd) ⟨hll', hel'⟩ hcv_eq hcl_eq hdm' hal_eq
    (hin' .values (by decide)) (hin' .level (by decide)) (hout' .flags (by decide))
    hfl' hinc' hdc' hdv' hpb' hperm_leg hel_eq (hout' .walk_vals (by decide))
    (hout' .walk_best (by decide)) (hout' .last_learned (by decide)) hm_out

public theorem legacy_densePropLit_of_framed {Γ : Env}
    (hWp : ∀ c s0, ∀ a m Q X, densePropLitSpecWith (densePropFrame c s0) a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_propagate_literal_body a m Q X) :
    ∀ a m Q X, Spec.fullDensePropLitSpec a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_propagate_literal_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨hlen, hw, hclear, hnd, ⟨hll, hel⟩, hcl0, hdm⟩ := hd
  obtain ⟨hcv, hal, _, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hP0 : DensePropPEx c s s (toFullHdr c s) :=
    ⟨hclear, hll, by rw [hte]; exact hw.frame_trail_lt 0 (Nat.zero_le _),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine hWp c s (c.hdr, lit, ()) m Q X ⟨toFullHdr c s, F0, F_cur, toArrVals s, R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    level0WitnessInv_of_legacy hlen hw hcl0, by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    hdm, open_dense densePropArrs_nodup hlen hel hP0 hm, ?_⟩
  intro ok h' vs' m' hfr hb' hlen' hw' hnd' hpr' hte' hnok hok hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    hcv', hal', _, hte_s', hpr_s', _, _, hcl_s', _, hfl', hdm', hinc', _, _, _, _, hm_out⟩ :=
    reconstruct_dense densePropArrs_nodup (by decide) hb' hlen' hm'
  have hrefs' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har', hal', ← hal]
    exact hfr.arena_refs
  have hd' := fullDenseInvW_of_denseProp hhdr' hlen_s' hel_s' hin' hout' hte_s' hcl_s'
    (by rw [hfr.dense_mode]; exact hdm) hdm' hrefs' hP' hw' hnd'
  exact hQ ok s' m' hd' (by rw [hcv', hfr.hdr.cur_vars, hcv]) (by rw [hfl']; exact hfr.fuel)
    (by rw [hpr_s', hpr', hpr]) (by rw [hte_s', ← hte]; exact hte')
    ((hout' .repr (by decide)).trans hP'.2.2.2.1) (by rw [hal', hfr.arena_len, hal])
    ((hout' .tmp_lits (by decide)).trans hP'.2.2.2.2.1) hrefs'
    ((hout' .tarjan_mark (by decide)).trans hP'.2.2.2.2.2.1)
    ((hout' .tarjan_reach (by decide)).trans hP'.2.2.2.2.2.2.1)
    ((hout' .scratch_buf (by decide)).trans hP'.2.2.2.2.2.2.2.1)
    ((hout' .work_stk1 (by decide)).trans hP'.2.2.2.2.2.2.2.2.1)
    ((hout' .work_stk2 (by decide)).trans hP'.2.2.2.2.2.2.2.2.2.1)
    ((hout' .glue_used (by decide)).trans hP'.2.2.2.2.2.2.2.2.2.2)
    (fun hf => let ⟨hu, hi⟩ := hnok hf; ⟨hu, by rw [hinc']; exact hi⟩)
    (fun ht => by rw [hinc']; exact hok ht) hm_out

public theorem legacy_denseProp_of_framed {Γ : Env}
    (hWp : ∀ c s0, ∀ a m Q X,
      densePropSpecWith (DenseArenaRefsPre s0) DensePropCallPFr (densePropFrame c s0) a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_propagate_body a m Q X) :
    ∀ a m Q X, Spec.fullDensePropSpec a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_propagate_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨hlen, hw, hclear, hnd, ⟨hll, hel⟩, hcl0, hdm⟩ := hd
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hP0 : DensePropPEx c s s (toFullHdr c s) :=
    ⟨hclear, hll, by rw [hte]; exact hw.frame_trail_lt 0 (Nat.zero_le _),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpre0 : DenseArenaRefsPre s (toFullHdr c s) (toArrVals s) := by
    change arenaClauseRefs s.core.arena (toFullHdr c s).arena_len.toNat = _
    rw [hal, arenaClauseRefs_eq_legacy]
  refine hWp c s (c.hdr, ()) m Q X ⟨toFullHdr c s, F0, F_cur, toArrVals s, R, hpre0,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    level0WitnessInv_of_legacy hlen hw hcl0, by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    hdm, open_dense densePropArrs_nodup hlen hel hP0 hm, ?_⟩
  intro ok h' vs' m' hfr hb' hlen' hw' hnd' _ hiff hnok hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    hcv', hal', _, hte_s', _, _, _, hcl_s', _, hfl', hdm', hinc', _, _, _, _, hm_out⟩ :=
    reconstruct_dense densePropArrs_nodup (by decide) hb' hlen' hm'
  have hrefs' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har', hal', ← hal]
    exact hfr.2.2.2.2.2
  have hd' := fullDenseInvW_of_denseProp hhdr' hlen_s' hel_s' hin' hout' hte_s' hcl_s'
    (hfr.2.2.2.2.1 hdm) hdm' hrefs' hP' hw' hnd'
  exact hQ ok s' m' hd' (by rw [hcv', hfr.2.1, hcv]) (by rw [hfl']; exact hfr.2.2.2.1)
    ((hout' .repr (by decide)).trans hP'.2.2.2.1) (by rw [hal', hfr.2.2.1, hal])
    ((hout' .tmp_lits (by decide)).trans hP'.2.2.2.2.1) hrefs'
    ((hout' .tarjan_mark (by decide)).trans hP'.2.2.2.2.2.1)
    ((hout' .tarjan_reach (by decide)).trans hP'.2.2.2.2.2.2.1)
    ((hout' .scratch_buf (by decide)).trans hP'.2.2.2.2.2.2.2.1)
    ((hout' .work_stk1 (by decide)).trans hP'.2.2.2.2.2.2.2.2.1)
    ((hout' .work_stk2 (by decide)).trans hP'.2.2.2.2.2.2.2.2.2.1)
    ((hout' .glue_used (by decide)).trans hP'.2.2.2.2.2.2.2.2.2.2)
    (by rw [hinc']; exact hiff)
    (fun hf => let ⟨hu, hi⟩ := hnok hf; ⟨hu, by rw [hinc']; exact hi⟩) hm_out

public theorem legacy_densePropUnit_of_framed {Γ : Env}
    (hWp : ∀ c s0, ∀ a m Q X, densePropUnitSpecWith (denseUnitFrame c s0) a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_propagate_unit_body a m Q X) :
    ∀ a m Q X, Spec.fullDensePropUnitSpec a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_propagate_unit_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨hlen, hw, hclear, hnd, ⟨hll, hel⟩, hcl0, hdm⟩ := hd
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hP0 : DenseUnitPEx c s s (toFullHdr c s) := ⟨hclear, hll, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine hWp c s (c.hdr, lit, ()) m Q X ⟨toFullHdr c s, F0, F_cur, toArrVals s, R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    coreWitnessInv_of_legacy hlen hw, by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    by simp [toFullHdr, hcl0], hdm, open_dense denseUnitArrs_nodup hlen hel hP0 hm, ?_⟩
  intro ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hnok hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    hcv', hal', _, _, _, _, _, hcl_s', _, hfl', hdm', _, _, _, _, _, hm_out⟩ :=
    reconstruct_dense denseUnitArrs_nodup (by decide) hb' hlen' hm'
  have hrefs' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har', hal', ← hal]
    exact hfr.arena_refs
  have hd' := fullDenseInvW_of_denseUnit hhdr' hlen_s' hel_s' hin' hout' hcl_s' hl0'
    (by rw [hfr.dense_mode]; exact hdm) hdm' hrefs' hP' hw' hnd'
  exact hQ ok s' m' hd' (by rw [hcv', hfr.hdr.cur_vars, hcv]) (by rw [hal', hfr.arena_len, hal])
    (by rw [hfl']; exact hfr.fuel) hrefs'
    ((hout' .tarjan_mark (by decide)).trans hP'.2.2.1)
    ((hout' .red_refs (by decide)).trans hP'.2.2.2.1)
    ((hout' .scratch_buf (by decide)).trans hP'.2.2.2.2.1)
    ((hout' .work_stk1 (by decide)).trans hP'.2.2.2.2.2.1)
    ((hout' .work_stk2 (by decide)).trans hP'.2.2.2.2.2.2.1)
    ((hout' .sim_sig (by decide)).trans hP'.2.2.2.2.2.2.2) hnok hm_out

public theorem legacy_denseFlushUnits_of_framed {Γ : Env}
    (hWp : ∀ c s0, ∀ a m Q X,
      denseFlushUnitsSpecWith (DenseArenaRefsPre s0) DensePropCallPFr
        (denseUnitFrame c s0) a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_flush_units_body a m Q X) :
    ∀ a m Q X, Spec.fullDenseFlushUnitsSpec a m Q X →
      Func.wp Γ Src.Dense.kissat_dense_flush_units_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨hlen, hw, hclear, hnd, ⟨hll, hel⟩, hcl0, hdm⟩ := hd
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hP0 : DenseUnitPEx c s s (toFullHdr c s) := ⟨hclear, hll, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpre0 : DenseArenaRefsPre s (toFullHdr c s) (toArrVals s) := by
    change arenaClauseRefs s.core.arena (toFullHdr c s).arena_len.toNat = _
    rw [hal, arenaClauseRefs_eq_legacy]
  refine hWp c s (c.hdr, ()) m Q X ⟨toFullHdr c s, F0, F_cur, toArrVals s, R, hpre0,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    coreWitnessInv_of_legacy hlen hw, by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    by simp [toFullHdr, hcl0], hdm, open_dense denseUnitArrs_nodup hlen hel hP0 hm, ?_⟩
  intro ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hnok hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    hcv', hal', _, _, _, _, _, hcl_s', _, hfl', hdm', _, _, _, _, _, hm_out⟩ :=
    reconstruct_dense denseUnitArrs_nodup (by decide) hb' hlen' hm'
  have hrefs' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har', hal', ← hal]
    exact hfr.2.2.2.2.2
  have hd' := fullDenseInvW_of_denseUnit hhdr' hlen_s' hel_s' hin' hout' hcl_s' hl0'
    (hfr.2.2.2.2.1 hdm) hdm' hrefs' hP' hw' hnd'
  exact hQ ok s' m' hd' (by rw [hcv', hfr.2.1, hcv]) (by rw [hal', hfr.2.2.1, hal])
    (by rw [hfl']; exact hfr.2.2.2.1) hrefs'
    ((hout' .tarjan_mark (by decide)).trans hP'.2.2.1)
    ((hout' .red_refs (by decide)).trans hP'.2.2.2.1)
    ((hout' .scratch_buf (by decide)).trans hP'.2.2.2.2.1)
    ((hout' .work_stk1 (by decide)).trans hP'.2.2.2.2.2.1)
    ((hout' .work_stk2 (by decide)).trans hP'.2.2.2.2.2.2.1)
    ((hout' .sim_sig (by decide)).trans hP'.2.2.2.2.2.2.2) hnok hm_out

public theorem legacy_resumeSparse_of_framed {Γ : Env} (body : Func [i64] [i64])
    (hWp : ∀ c, ∀ a m Q X,
      resumeSparseSpecWith false ResumeSparseHFr ResumeSparseExtRel (resumeSparseFrame c) a m Q X →
      Func.wp Γ body a m Q X) :
    ∀ a m Q X, Spec.fullRebuildWatchesM6Spec a m Q X → Func.wp Γ body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, ext, s, R, rfl, hcfg, hext, hd, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw, hclear, hnd, ⟨hll, hel⟩, hcl0, hdm⟩ := hd.exists_witness
  obtain ⟨_, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hP0 : ResumeSparsePEx c s (toFullHdr c s) :=
    ⟨hclear, by rw [hte]; exact hw.frame_trail_lt 0 (Nat.zero_le _)⟩
  refine hWp c (c.hdr, ()) m Q X ⟨toFullHdr c s, F0, ext, toArrVals s, R, ⟨hcfg, hext⟩,
    denseHdrBounds_of_legacy hlen, denseM6CapBounds_of_legacy c s,
    arrLensOk_of_legacy hlen (by decide), ⟨F_cur, level0WitnessInv_of_legacy hlen hw hcl0⟩,
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    by rw [hal]; exact lastLearnedWf_of_legacy hll, hdm,
    open_denseM6 resumeSparseArrs_nodup hlen hel hP0 hm, ?_⟩
  intro r h' ext' vs' m' hm6g' _ _ hb' hlen' ⟨F_cur', hw'⟩ hwat' hnd' hll' hdm' _ hfl' hr h20 hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    _, hal', _, hte', _, _, _, hcl', _, hfl_s', hdm_s', _, _, _, _, _, hm_out⟩ :=
    reconstruct_denseM6 resumeSparseArrs_nodup (by decide) hb' hlen' hm'
  have hw_leg := fullWitnessInv_of_resume hhdr' hlen_s' hin' hout' hte' hcl' hP'.2 hw' hwat'
  have hnd_leg : FullArenaVarsNodup s' := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har', hal']; exact hnd')
  have hll_leg : FullLastLearnedWf s' := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    have hll_eq : s'.scratch.last_learned = vs'.last_learned := hin' .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har', hal', hll_eq]; exact hll')
  have hcl0' : s'.core.cur_level = 0 := by rw [hcl', hw'.cur_level_zero]; rfl
  refine hQ r ext' s' m' ⟨hm6g'.cfg, hm6g'.len, ⟨⟨hlen_s', F_cur', hw_leg⟩,
    fullLitMarksClear_of_extra (by decide) (by decide) hout' hP'.1,
    hnd_leg, ⟨hll_leg, hel_s'⟩, hdm_s'.trans hdm'⟩⟩
    hcl0' (by rw [hfl_s']; exact hfl') hr h20 hm_out

public theorem legacy_enterDenseEx_of_framed {Γ : Env}
    (hWp : ∀ c, ∀ a m Q X,
      enterDenseExSpecWith EnterDenseHFr M6ExtW2aRelLegacy (enterDenseFrame c) a m Q X →
      Func.wp Γ Src.Dense.kissat_enter_dense_mode_extended_body a m Q X) :
    ∀ a m Q X, Spec.fullEnterDenseExM6Spec a m Q X →
      Func.wp Γ Src.Dense.kissat_enter_dense_mode_extended_body a m Q X := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨c, F0, ext, s, R, rfl, hcfg, hext, hlen, hcore, hclear, hnd, ⟨hll, hel⟩, hoom, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hcore.witness
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  refine hWp c (c.hdr, cl, ()) m Q X ⟨toFullHdr c s, F0, ext, toArrVals s, R, ⟨hcfg, hext⟩,
    denseHdrBounds_of_legacy hlen, denseM6CapBounds_of_legacy c s,
    arrLensOk_of_legacy hlen (by decide), ⟨F_cur, coreWitnessInv_of_legacy hlen hw⟩,
    denseWatchLargeOk_of_legacy hlen hw.bcp_ok,
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    by rw [hal]; exact lastLearnedWf_of_legacy hll, hoom,
    open_denseM6 enterDenseArrs_nodup hlen hel (enterDensePEx_of_legacy hlen hw hclear) hm, ?_⟩
  intro ok h' ext' vs' m' hm6g' hw2a' hfr hb' hlen' hnd' hll' hfl' hl0' ⟨F_cur', hw'⟩
    honT honF hwatF hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    hcv', hal', _, _, _, _, _, hcl', _, hfl_s', hdm_s', _, _, _, _, _, hm_out⟩ :=
    reconstruct_denseM6 enterDenseArrs_nodup (by decide) hb' hlen' hm'
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr']
    cases ok with
    | true => exact denseWatchLargeOk_of_dense_nz (honT rfl)
    | false =>
      exact denseWatchLargeOk_congr (hwatF rfl) rfl rfl rfl rfl
        (hin' .arena (by decide)) (hin' .watch_vec (by decide))
        (hin' .watch_stk (by decide))
  have hw_leg := coreWitnessInv_to_legacy hlen_s' (by rw [hhdr', hcl'])
    (by rw [hhdr']
        change FrameDecOk h' ((toArrVals s').get .frame_dec)
        rw [hout' .frame_dec (by decide)]; exact hP'.2.1)
    (by rw [hhdr']
        exact coreWitnessInv_congr_vals (hin' .values (by decide)) (hin' .level (by decide))
          (hin' .reason (by decide)) (hin' .trail (by decide)) (hin' .trail_pos (by decide))
          (hin' .frame_trail (by decide)) (hin' .watch_vec (by decide))
          (hin' .arena (by decide)) (hin' .watch_stk (by decide)) hw')
    (denseWatchLargeOk_congr hwat_s' rfl rfl rfl rfl
      (by rfl) (by rfl) (by rfl))
  have hcl0' : s'.core.cur_level = 0 := by rw [hcl', hl0']; rfl
  have hclear' : FullLitMarksClear c s' :=
    fullLitMarksClear_of_extra (by decide) (by decide) hout' hP'.1
  have hnd' : FullArenaVarsNodup s' := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har', hal']; exact hnd')
  have hll' : FullLastLearnedWf s' := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    have hll_eq : s'.scratch.last_learned = vs'.last_learned := hin' .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har', hal', hll_eq]; exact hll')
  refine hQ ok ext' s' m' hm6g'.cfg hm6g'.len hw2a' hlen_s' hclear' hnd' ⟨hll', hel_s'⟩
    (by rw [hcv', hfr.2, hcv]) (by rw [hfl_s']; exact hfl')
    (fun ht => ⟨⟨⟨hlen_s', F_cur', hw_leg⟩, hclear', hnd', ⟨hll', hel_s'⟩, hcl0',
      by rw [hdm_s']; exact honT ht⟩, fun _ => ⟨hcl0', by rw [hdm_s']; exact honT ht⟩⟩)
    (fun hf => ⟨⟨⟨hlen_s', F_cur', hw_leg⟩, hclear', hnd', ⟨hll', hel_s'⟩,
      by rw [hdm_s']; exact honF hf⟩, hcl0'⟩) hm_out

public theorem legacy_enterDense_of_framed {Γ : Env}
    (hWp : ∀ c, ∀ a m Q X,
      enterDenseSpecWith EnterDenseHFr M6ExtW2aRelLegacy (enterDenseFrame c) a m Q X →
      Func.wp Γ Src.Dense.kissat_enter_dense_mode_body a m Q X) :
    ∀ a m Q X, Spec.fullEnterDenseM6Spec a m Q X →
      Func.wp Γ Src.Dense.kissat_enter_dense_mode_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨c, F0, ext, s, R, rfl, hcfg, hext, hlen, hcore, hclear, hnd, ⟨hll, hel⟩, hoom, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hcore.witness
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  refine hWp c (c.hdr, ()) m Q X ⟨toFullHdr c s, F0, ext, toArrVals s, R, ⟨hcfg, hext⟩,
    denseHdrBounds_of_legacy hlen, denseM6CapBounds_of_legacy c s,
    arrLensOk_of_legacy hlen (by decide), ⟨F_cur, coreWitnessInv_of_legacy hlen hw⟩,
    denseWatchLargeOk_of_legacy hlen hw.bcp_ok,
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    by rw [hal]; exact lastLearnedWf_of_legacy hll, hoom,
    open_denseM6 enterDenseArrs_nodup hlen hel (enterDensePEx_of_legacy hlen hw hclear) hm, ?_⟩
  intro ok h' ext' vs' m' hm6g' hw2a' hfr hb' hlen' hnd' hll' hfl' hl0' ⟨F_cur', hw'⟩
    honT honF hwatF hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_s', hin', hout',
    hcv', hal', _, _, _, _, _, hcl', _, hfl_s', hdm_s', _, _, _, _, _, hm_out⟩ :=
    reconstruct_denseM6 enterDenseArrs_nodup (by decide) hb' hlen' hm'
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr']
    cases ok with
    | true => exact denseWatchLargeOk_of_dense_nz (honT rfl)
    | false =>
      exact denseWatchLargeOk_congr (hwatF rfl) rfl rfl rfl rfl
        (hin' .arena (by decide)) (hin' .watch_vec (by decide))
        (hin' .watch_stk (by decide))
  have hw_leg := coreWitnessInv_to_legacy hlen_s' (by rw [hhdr', hcl'])
    (by rw [hhdr']
        change FrameDecOk h' ((toArrVals s').get .frame_dec)
        rw [hout' .frame_dec (by decide)]; exact hP'.2.1)
    (by rw [hhdr']
        exact coreWitnessInv_congr_vals (hin' .values (by decide)) (hin' .level (by decide))
          (hin' .reason (by decide)) (hin' .trail (by decide)) (hin' .trail_pos (by decide))
          (hin' .frame_trail (by decide)) (hin' .watch_vec (by decide))
          (hin' .arena (by decide)) (hin' .watch_stk (by decide)) hw')
    (denseWatchLargeOk_congr hwat_s' rfl rfl rfl rfl
      (by rfl) (by rfl) (by rfl))
  have hcl0' : s'.core.cur_level = 0 := by rw [hcl', hl0']; rfl
  have hclear' : FullLitMarksClear c s' :=
    fullLitMarksClear_of_extra (by decide) (by decide) hout' hP'.1
  have hnd' : FullArenaVarsNodup s' := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [har', hal']; exact hnd')
  have hll' : FullLastLearnedWf s' := by
    have har' : s'.core.arena = vs'.arena := hin' .arena (by decide)
    have hll_eq : s'.scratch.last_learned = vs'.last_learned := hin' .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [har', hal', hll_eq]; exact hll')
  refine hQ ok ext' s' m' hm6g'.cfg hm6g'.len hw2a' hlen_s' hclear' hnd' ⟨hll', hel_s'⟩
    (by rw [hcv', hfr.2, hcv]) (by rw [hfl_s']; exact hfl')
    (fun ht => ⟨⟨hlen_s', F_cur', hw_leg⟩, hclear', hnd', ⟨hll', hel_s'⟩, hcl0',
      by rw [hdm_s']; exact honT ht⟩)
    (fun hf => ⟨⟨⟨hlen_s', F_cur', hw_leg⟩, hclear', hnd', ⟨hll', hel_s'⟩,
      by rw [hdm_s']; exact honF hf⟩, hcl0'⟩) hm_out

/-- Stage-2a segment certificate delegating all `10` `Dense` functions to `Proofs.Dense.*`. -/
public theorem dense_cert : SegCert Spec.deps Src.Dense.fns Spec.specs := by
  intro Γ hDeps hSat
  simp only [Spec.deps, Env.Sat.append_iff] at hDeps
  rcases hDeps with ⟨⟨⟨⟨⟨hAr, hBk⟩, hCl⟩, hCol⟩, hPs⟩, hWa⟩
  have hArenaNext := LeanQbe.T.Examples.Kissat.Spec.Arena.has_kissat_arena_next hAr
  have hAssign := Backtrack.Spec.has_kissat_assign_at_level hBk
  have hBacktrack := Backtrack.Spec.has_kissat_backtrack hBk
  have hAddUnit := Clause.Spec.has_kissat_assign_unit hCl
  have hLitRank := Collect.Spec.has_kissat_collect_lit_rank hCol
  have hSweepBins := Collect.Spec.has_kissat_flush_binary_watches hCol
  have hSweep := Collect.Spec.has_kissat_sparse_collect_s13 hCol
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPs
  have hFlush := PropSearch.Spec.has_kissat_flush_trail hPs
  have hWatchPush := Watch.Spec.has_kissat_push_watch_impl hWa
  have hWatchPushFull := Watch.Spec.has_kissat_push_watch hWa
  have hSort := Watch.Spec.has_kissat_sort_binary_watches hWa
  have hEx := Spec.has_kissat_enter_dense_mode_extended hSat
  have hNosort := Spec.has_kissat_resume_sparse_nosort hSat
  have hPropLit := Spec.has_kissat_dense_propagate_literal hSat
  have hPropUnit := Spec.has_kissat_dense_propagate_unit hSat
  exact
    ⟨ SpecEntry.Impl.of (fun a m Q X hs =>
        Proofs.Dense.kissat_count_occurrences_wp Γ a m Q X
          (countOccurrences_legacy_le a m Q X hs))
    , SpecEntry.Impl.of (legacy_enterDenseEx_of_framed fun c =>
        Proofs.Dense.kissat_enter_dense_mode_extended_wp_framed Γ EnterDenseHFr enterDenseHFr_ops
          M6ExtW2aRelLegacy m6ExtW2aRelLegacy_refl m6ExtW2aRelLegacy_trans
          (enterDenseFrame c) (enterDenseFrame_congr c)
          (adapt_backtrack c hBacktrack) (adapt_flushTrail c hFlush)
          (adapt_sparseCollectCore c hSweep) (adapt_searchPropCore c hProp)
          (adapt_flushBinWatches c hSweepBins)
          (adapt_pushWatch "kissat_push_watch" c enterDenseArrs enterDenseArrs_nodup
            (by decide) (by decide) (EnterDensePEx c)
            (fun _ _ h => ⟨h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ h => h) hWatchPushFull)
          hArenaNext)
    , SpecEntry.Impl.of (legacy_enterDense_of_framed fun c =>
        Proofs.Dense.kissat_enter_dense_mode_wp_framed Γ EnterDenseHFr M6ExtW2aRelLegacy
          (enterDenseFrame c) (adapt_enterDenseEx c hEx))
    , SpecEntry.Impl.of (legacy_resumeSparse_of_framed _ fun c =>
        Proofs.Dense.kissat_resume_sparse_nosort_wp_framed Γ false ResumeSparseHFr
          resumeSparseHFr_ops ResumeSparseExtRel (fun _ => trivial) (fun _ _ => trivial)
          (resumeSparseFrame c) (resumeSparseFrame_congr c)
          (adapt_sparseCollectL0 c hSweep) (adapt_searchPropL0 c hProp))
    , SpecEntry.Impl.of (legacy_resumeSparse_of_framed _ fun c =>
        Proofs.Dense.kissat_resume_sparse_mode_wp_framed Γ false ResumeSparseHFr
          ResumeSparseExtRel (resumeSparseFrame c)
          (adapt_resumeSparseNosort c hNosort) (adapt_sortBinWatches c hSort))
    , SpecEntry.Impl.of (legacy_densePropLit_of_framed fun c s0 =>
        Proofs.Dense.kissat_dense_propagate_literal_wp_framed Γ (densePropFrame c s0)
          (densePropFrame_congr c s0) (adapt_assignAtLevel c s0 hAssign))
    , SpecEntry.Impl.of (legacy_denseProp_of_framed fun c s0 =>
        Proofs.Dense.kissat_dense_propagate_wp_framed Γ (DenseArenaRefsPre s0) DensePropCallPFr
          (densePropCallPFr_ops s0) (densePropFrame c s0) (densePropFrame_congr c s0)
          (adapt_densePropLit c s0 hPropLit))
    , SpecEntry.Impl.of (legacy_densePropUnit_of_framed fun c s0 =>
        Proofs.Dense.kissat_dense_propagate_unit_wp_framed Γ (denseUnitFrame c s0)
          (denseUnitFrame_congr c s0) (adapt_assignUnit c s0 hAddUnit))
    , SpecEntry.Impl.of (legacy_denseFlushUnits_of_framed fun c s0 =>
        Proofs.Dense.kissat_dense_flush_units_wp_framed Γ (DenseArenaRefsPre s0) DensePropCallPFr
          (densePropCallPFr_ops s0) (denseUnitFrame c s0) (denseUnitFrame_congr c s0)
          (adapt_densePropUnit c s0 hPropUnit))
    , SpecEntry.Impl.of (legacy_watchLargeClauses_of_framed fun c s0 =>
        Proofs.Dense.kissat_watch_large_clauses_wp_framed Γ (watchLargeFrame c s0)
          (watchLargeFrame_congr c s0) hArenaNext hLitRank
          (adapt_pushWatch "kissat_push_watch_impl" c watchLargeArrs watchLargeArrs_nodup
            (by decide) (by decide) (WatchLargePEx s0)
            (fun _ _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ _ _ h => h) hWatchPush))
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
