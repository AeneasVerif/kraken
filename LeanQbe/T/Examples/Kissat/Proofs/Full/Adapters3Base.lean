/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Shard 3 Adapter Base Helpers (`Proofs.Full.Adapters3Base`)

Shared `ArrSet` carve/merge delegates to `ArrContractLemmas`, `BtHdr`, and `ArrContract`-backed
callee bridges (`assignAtLevel_deact_core_le`, `defragVectors_core_le`, `backtrack_raw_le`,
`backtrack_cw_le`) used across `Adapters1`/`Adapters3*`/`ExportCnf*`/`DetEnv` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-! ## 1. Shared `ArrSet` Carve/Merge Delegates & Common Invariant Helpers -/

@[expose] public def patchArr (sub : List ArrayFieldTag) (vs' vs : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a

private theorem patchArr_eq_patch (sub : List ArrayFieldTag) (vs' vs : ArrVals) :
    patchArr sub vs' vs = ArrVals.patch sub vs vs' := by
  apply ArrVals.ext; intro a; unfold patchArr
  rw [ArrVals.get_ofFn, ArrVals.patch_get]

public theorem patchArr_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) : patchArr sub vs' vs a = vs' a := by
  rw [patchArr_eq_patch, ArrVals.patch_get_of_mem ha]

public theorem patchArr_not_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) : patchArr sub vs' vs a = vs a := by
  rw [patchArr_eq_patch, ArrVals.patch_get_of_not_mem ha]

public theorem patchArr_eq {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    (h : ∀ a ∉ sub, vs' a = vs a) : patchArr sub vs' vs = vs' := by
  rw [patchArr_eq_patch]; exact ArrVals.patch_eq_of_not_mem h

private theorem arrLen_ge {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) (a : ArrayFieldTag) (ha : a ∈ as)
    {n : Nat} (hle : n ≤ expectedArrLen h a) : n ≤ (vs a).length :=
  Nat.le_trans hle (Nat.le_of_eq (hl a ha).symm)

public theorem arrLensOk_sub {h : FullHdr} {sub as : List ArrayFieldTag} {vs : ArrVals}
    (hsub : sub ⊆ as) (hl : ArrLensOk h as vs) : ArrLensOk h sub vs :=
  ArrLensOk.subset hsub hl

public theorem arrLensOk_patch {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals} (hl' : ArrLensOk h' sub vs') (hl : ArrLensOk h as vs) :
    ArrLensOk h' as (patchArr sub vs' vs) := by
  rw [patchArr_eq_patch]; exact ArrLensOk.patch hc hl hl'

public theorem arrSet_carve_mem {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ Rest) m) :
    ((Eq (h.At hp) ⋆ ArrSet h sub vs) ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m := by
  simpa only [sep_assoc] using ArrSet.carve_mem hsub hnd_as hnd_sub hp h vs hm

public theorem arrSet_merge_mem {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : ((Eq (h'.At hp) ⋆ ArrSet h' sub vs') ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' as (patchArr sub vs' vs) ⋆ Rest) m' := by
  rw [patchArr_eq_patch]
  exact ArrSet.merge_patch_mem hsub hnd_as hnd_sub hp hc (by simpa only [sep_assoc] using hm')

public theorem arrSet_merge_eq {as sub : List ArrayFieldTag}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hun : ∀ a ∉ sub, vs' a = vs a) {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : ((Eq (h'.At hp) ⋆ ArrSet h' sub vs') ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ Rest) m' :=
  ArrSet.merge_eq_mem hsub hnd_as hnd_sub hp hc hun (by simpa only [sep_assoc] using hm')

@[expose] public def assignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]
public theorem assignArrs_nodup : assignArrs.Nodup := by decide

public theorem assignMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    Spec.Backtrack.AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail
      vs.trail_pos = (Eq (h.At hp) ⋆ ArrSet h assignArrs vs) := by
  simp only [Spec.Backtrack.AssignMem, assignArrs, ArrSet, List.map, ArrSet.sepL, arrset_simp,
    sep_emp, sep_assoc]

@[expose] public def assignDeactArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

public theorem watchPushArrs_nodup : Spec.Watch.watchPushArrs.Nodup := by decide

@[expose] public def backtrackArrs : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best, .flags, .level, .reason, .trail, .trail_pos,
   .q_stamp, .frame_trail, .heap, .pos, .score]
public theorem backtrackArrs_nodup : backtrackArrs.Nodup := by decide

public theorem backtrackMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    Spec.Backtrack.BacktrackMem hp h vs.values vs.phases_target vs.phases_best vs.flags vs.level
      vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score =
    (Eq (h.At hp) ⋆ ArrSet h backtrackArrs vs) := by
  simp only [Spec.Backtrack.BacktrackMem, backtrackArrs, ArrSet, List.map, ArrSet.sepL, arrset_simp,
    sep_emp, sep_assoc]

public theorem watchHdrBounds_of_dense {h : FullHdr} (hb : DenseHdrBounds h) :
    Spec.Watch.WatchHdrBounds h := ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩

public theorem sep_norm {P Q : Mem 64 → Prop} {m : Mem 64}
    (h : P m) (heq : P = Q := by simp only [sep_emp, emp_sep, sep_assoc]; try sep_perm) :
    Q m := heq ▸ h

public theorem dimacs2_lt_i31 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 31 := by
  unfold dimacsBound at h; omega

public theorem denseHdrBounds_of_cfg_len {h h' : FullHdr} (hc : h.CfgEq h')
    (hb : DenseHdrBounds h) (htel : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hprl : h'.propagated.toNat ≤ h'.trail_end.toNat) (hcv : h'.cur_vars = h.cur_vars)
    (hal_le : h'.arena_len.toNat ≤ h'.arena_cap.toNat) (hwl_le : h'.wlen.toNat ≤ h'.wcap.toNat) :
    DenseHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have har : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  { max_vars_lt := hmax ▸ hb.max_vars_lt, arena_cap_lt := har ▸ hb.arena_cap_lt
    wcap_lt := hwc ▸ hb.wcap_lt, cur_vars_le := by rw [hcv, hmax]; exact hb.cur_vars_le
    arena_len_le := hal_le, wlen_le := hwl_le, trail_end_le := htel, propagated_le := hprl }

public theorem denseHdrBounds_of_cfg {h h' : FullHdr} (hc : h.CfgEq h')
    (hb : DenseHdrBounds h) (htel : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hprl : h'.propagated.toNat ≤ h'.trail_end.toNat)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) : DenseHdrBounds h' :=
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  denseHdrBounds_of_cfg_len hc hb htel hprl hcv
    (by rw [hal, hac]; exact hb.arena_len_le) (by rw [hwl, hwc]; exact hb.wlen_le)

public theorem level0Witness_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (hcl0 : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hte : h'.trail_end = h.trail_end) (hinc : h'.inconsistent = h.inconsistent)
    (har_cl : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hwat : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (hsrch : Spec.Arena.arenaLargeSrchOk
      (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos) :
    Level0WitnessInv F0 F_cur h' vs' :=
  { cur_level_zero := hcl0, ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := hinc ▸ hw.inconsistent_sound, arena := har_cl, watches := hwat
    trail_lits_lt := hte ▸ hcv ▸ htr ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ htr ▸ hw.trail_vars_nodup
    vals_domain := hcv ▸ hva ▸ hw.vals_domain
    vals_neg_iff := hcv ▸ hva ▸ hw.vals_neg_iff
    trail_vals_true := hte ▸ htr ▸ hva ▸ hw.trail_vals_true
    vals_lvl_zero := hcv ▸ hva ▸ hlv ▸ hw.vals_lvl_zero
    vals_level0_sound := hcv ▸ hva ▸ hw.vals_level0_sound
    trail_pos_inv := hte ▸ htp ▸ htr ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hva ▸ hrs ▸ hw.vals_level0_rsn_none
    srch_ok := hsrch }

public theorem coreWitness_preserve_level0_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcl0 : h'.cur_level = 0#64) (_hdm : h'.dense_mode = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent) (har_cl : ArenaClausesInv F_cur h'.cur_vars.toNat
      h'.arena_len.toNat vs'.arena)
    (hwat : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (hsrch : Spec.Arena.arenaLargeSrchOk
      (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena)
    (hvals : vs'.values = vs.values) (hlev : vs'.level = vs.level)
    (hrsn : vs'.reason = vs.reason) (htrl : vs'.trail = vs.trail)
    (htpos : vs'.trail_pos = vs.trail_pos) (_hftr : vs'.frame_trail = vs.frame_trail)
    (hte : h'.trail_end = h.trail_end) (hcl0_in : h.cur_level = 0#64) :
    CoreWitnessInv F0 F_cur h' vs' :=
  (level0Witness_congr (hw.toLevel0 hcl0_in) hcl0 hcv hte hinc har_cl hwat hsrch
    hvals hlev hrsn htrl htpos).toCore0

public theorem coreWitness_lvl0_of_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs1 vs2 : ArrVals} (tok : Spec.Clause.ClauseTrailOk F0 F_cur h' vs1)
    (hcl0 : h'.cur_level = 0#64)
    (har_cl : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs2.arena)
    (hwat : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk)
    (hsrch : Spec.Arena.arenaLargeSrchOk
      (arenaClauseRefs vs2.arena h'.arena_len.toNat) vs2.arena)
    (hva : vs2.values = vs1.values) (hlv : vs2.level = vs1.level) (hrs : vs2.reason = vs1.reason)
    (htr : vs2.trail = vs1.trail) (htp : vs2.trail_pos = vs1.trail_pos)
    (_hft : vs2.frame_trail = vs1.frame_trail) : CoreWitnessInv F0 F_cur h' vs2 := by
  have hcl0_nat : h'.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hl0 : Level0WitnessInv F0 F_cur h' vs2 :=
    { cur_level_zero := hcl0, ext_sound := tok.ext_sound
      inconsistent_sound := tok.inconsistent_sound, arena := har_cl, watches := hwat
      trail_lits_lt := htr ▸ tok.trail_lits_lt, trail_vars_nodup := htr ▸ tok.trail_vars_nodup
      vals_domain := hva ▸ tok.vals_domain, vals_neg_iff := hva ▸ tok.vals_neg_iff
      trail_vals_true := htr ▸ hva ▸ tok.trail_vals_true
      vals_lvl_zero := fun l hl h1 => by
        rw [hlv]; exact Nat.le_zero.mp (hcl0_nat ▸ tok.vals_lvl_le l hl (hva ▸ h1))
      vals_level0_sound := fun l hl h1 =>
        tok.vals_level0_sound l hl (hva ▸ h1)
          (Nat.le_zero.mp (hcl0_nat ▸ tok.vals_lvl_le l hl (hva ▸ h1)))
      trail_pos_inv := htp ▸ htr ▸ tok.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 => by
        rw [hrs]; exact tok.vals_level0_rsn_none l hl (hva ▸ h1)
          (Nat.le_zero.mp (hcl0_nat ▸ tok.vals_lvl_le l hl (hva ▸ h1)))
      srch_ok := hsrch }
  exact hl0.toCore0

/-! ## 2. `ArrContract`-Backed Callee Bridges (`assignAtLevel`, `defrag`, `backtrack`) -/

public theorem assignAtLevel_deact_core_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : assignDeactArrs ⊆ as)
    {hp : BitVec 64} {lit rsn alvl : BitVec 32} {m : Mem 64}
    {Q : Post []} {X : XPost} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hmv : h.max_vars.toNat < 2 ^ 31) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hl : ArrLensOk h as vs) (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hnoop : (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) → Q () m)
    (hact : ¬ (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) →
      ∀ flags' unass' qsi' qss' qf' ql' hl' qp' qn' hp' ps' phases' m',
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        qp'.length = h.max_vars.toNat → qn'.length = h.max_vars.toNat →
        hp'.length = h.max_vars.toNat → ps'.length = h.max_vars.toNat →
        (alvl ≠ 0#32 →
          qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp ∧ qf' = h.q_first ∧
          ql' = h.q_last ∧ hl' = h.heap_len ∧ qp' = vs.q_prev ∧ qn' = vs.q_next ∧
          hp' = vs.heap ∧ ps' = vs.pos) →
        let h' := (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
          unass').set_unflushed
            (if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed)).set_q_search_idx
          qsi').set_q_search_stamp qss').set_q_first qf').set_q_last ql').set_heap_len hl'
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs.level.set (lit.toNat / 2) alvl
            reason := vs.reason.set (lit.toNat / 2) (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
        (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q () m') :
    Spec.Backtrack.assignAtLevelSpec (hp, lit, rsn, alvl, ()) m Q X := by
  have hok : Spec.Backtrack.AssignOk h vs.values vs.phases vs.flags vs.level
      vs.reason vs.trail vs.trail_pos :=
    { cur_vars_le := hcv, max_vars_lt := hmv
      vals_len := arrLen_ge hl .values (hsub (by decide)) (Nat.mul_le_mul_left 2 hcv)
      ph_len := arrLen_ge hl .phases (hsub (by decide)) hcv
      fl_len := arrLen_ge hl .flags (hsub (by decide)) hcv
      lvl_len := arrLen_ge hl .level (hsub (by decide)) hcv
      rsns_len := arrLen_ge hl .reason (hsub (by decide)) hcv
      tpos_len := arrLen_ge hl .trail_pos (hsub (by decide)) hcv
      trl_len := arrLen_ge hl .trail (hsub (by decide)) (Nat.le_refl _) }
  have hdok : Spec.Backtrack.AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos
      vs.score :=
    { qp_len := arrLen_ge hl .q_prev (hsub (by decide)) hcv
      qn_len := arrLen_ge hl .q_next (hsub (by decide)) hcv
      qs_len := arrLen_ge hl .q_stamp (hsub (by decide)) hcv
      hp_len := arrLen_ge hl .heap (hsub (by decide)) hcv
      ps_len := arrLen_ge hl .pos (hsub (by decide)) hcv
      sc_len := arrLen_ge hl .score (hsub (by decide)) hcv }
  refine ArrContract.widen_bare
    (Proofs.Backtrack.assignAtLevelDeactC_widen hsub hnd frameCfgStable_emp)
    () h vs R ⟨hok, Or.inr hdok⟩ hm (fun _ hnc => hnoop hnc) ?_
  rintro ⟨⟩ h' vs' m' ⟨_, hnc, hbr⟩ hm'
  dsimp only [Proofs.Backtrack.assignAtLevelDeactC] at hm'
  have hph_len : ∀ ph',
      ph' = (if h.probing = 0#64 then
        vs.phases.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
        else vs.phases) →
      ph'.length = h.max_vars.toNat := fun ph' heq => by
    rw [heq]; split
    · rw [List.length_set]; exact hl .phases (hsub (by decide))
    · exact hl .phases (hsub (by decide))
  by_cases hal : alvl = 0#32
  · have hnot : ¬ (alvl ≠ 0#32) := fun h0 => h0 hal
    simp only [hnot, ↓reduceIte] at hbr
    rcases hbr with ⟨⟨unass', qsi', qss', qf', ql', hl', hh'⟩,
      hvals', hph', hlvl', hrsns', htrl', htpos', hfl', hqp', hqn', hqs', hhp', hps', hsc'⟩
    have hh_eq : h' = (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
        unass').set_unflushed (h.unflushed + 1#64)).set_q_search_idx
        qsi').set_q_search_stamp qss').set_q_first qf').set_q_last ql').set_heap_len hl' := by
      rw [hh']; cases h; rfl
    have hvs_eq : ArrVals.patch Proofs.Backtrack.assignDeactArrs vs vs' =
        { vs with
          values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := vs'.flags, level := vs.level.set (lit.toNat / 2) 0#32
          reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
          trail := vs.trail.set h.trail_end.toNat lit
          trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
          phases := vs'.phases, q_prev := vs'.q_prev, q_next := vs'.q_next,
          heap := vs'.heap, pos := vs'.pos } := by
      dsimp only [Proofs.Backtrack.assignDeactArrs, ArrVals.patch, ArrVals.set, ArrVals.get]
      rw [hvals', hlvl', hrsns', htrl', htpos', hqs', hsc']
    have hact' := hact hnc vs'.flags unass' qsi' qss' qf' ql' hl' vs'.q_prev vs'.q_next
      vs'.heap vs'.pos vs'.phases m'
      (hfl'.trans (hl .flags (hsub (by decide)))) (hph_len _ hph')
      (hqp'.trans (hl .q_prev (hsub (by decide)))) (hqn'.trans (hl .q_next (hsub (by decide))))
      (hhp'.trans (hl .heap (hsub (by decide)))) (hps'.trans (hl .pos (hsub (by decide))))
      (fun hnz => absurd hal hnz)
    simp only [hal, ↓reduceIte] at hact'
    rw [hh_eq, hvs_eq] at hm'
    exact hact' hm'
  · simp only [hal, ne_eq, not_false_eq_true, ↓reduceIte] at hbr
    rcases hbr with ⟨hh', hvals', hph', hfl', hlvl', hrsns', htrl', htpos',
      hqp', hqn', hqs', hhp', hps', hsc'⟩
    let v := lit.toNat / 2
    let unass' := if (vs.flags[v]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat then
      h.unassigned - 1#64 else h.unassigned
    have hh_eq : h' = (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
        unass').set_unflushed h.unflushed).set_q_search_idx h.q_search_idx).set_q_search_stamp
        h.q_search_stamp).set_q_first h.q_first).set_q_last h.q_last).set_heap_len h.heap_len := by
      rw [hh']; dsimp only [Spec.Backtrack.assignHdrSet, unass', v]
      simp only [hal, ↓reduceIte]; cases h; rfl
    have hvs_eq : ArrVals.patch Proofs.Backtrack.assignDeactArrs vs vs' =
        { vs with
          values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := vs.flags, level := vs.level.set v alvl, reason := vs.reason.set v rsn
          trail := vs.trail.set h.trail_end.toNat lit
          trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
          phases := vs'.phases } := by
      dsimp only [Proofs.Backtrack.assignDeactArrs, ArrVals.patch, ArrVals.set, ArrVals.get]
      rw [hvals', hfl', hlvl', hrsns', htrl', htpos', hqp', hqn', hqs', hhp', hps', hsc']
    have hact' := hact hnc vs.flags unass' h.q_search_idx h.q_search_stamp h.q_first h.q_last
      h.heap_len vs.q_prev vs.q_next vs.heap vs.pos vs'.phases m'
      (hl .flags (hsub (by decide))) (hph_len _ hph')
      (hl .q_prev (hsub (by decide))) (hl .q_next (hsub (by decide)))
      (hl .heap (hsub (by decide))) (hl .pos (hsub (by decide)))
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    simp only [hal, ↓reduceIte] at hact'
    rw [hh_eq, hvs_eq] at hm'
    exact hact' hm'

public theorem defragVectors_core_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Watch.watchPushArrs ⊆ as)
    {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} (hb : Spec.Watch.WatchHdrBounds h) (hl : ArrLensOk h as vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hpost : ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      Spec.Watch.WatchHdrBounds (Spec.Watch.defragHdr h wlen') →
      ArrLensOk (Spec.Watch.defragHdr h wlen') Spec.Watch.watchPushArrs
        (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') →
      WatchStackLayout (Spec.Watch.defragHdr h wlen').cur_vars.toNat
        (Spec.Watch.defragHdr h wlen').wlen.toNat wvec' wstk' →
      (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
      (∀ l < 2 * h.cur_vars.toNat, watchSize wvec' l = watchSize vs.watch_vec l ∧
        ∀ k < watchSize vs.watch_vec l,
          wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
      (Eq ((Spec.Watch.defragHdr h wlen').At hp) ⋆ ArrSet (Spec.Watch.defragHdr h wlen') as
          (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆ R) m' →
      Q () m') :
    Spec.Watch.defragVectorsSpec (hp, ()) m Q X := by
  refine ArrContract.widen_bare
    (Proofs.Watch.defragVectorsC_widen hsub hnd frameCfgStable_emp)
    () h vs R ⟨hb, ArrLensOk.subset hsub hl, hlay⟩ hm (fun _ h => False.elim h) ?_
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wlen', rfl⟩, hb', hl', hlay', hge1, hpres⟩ hm'
  exact hpost wlen' vs'.watch_vec vs'.watch_stk vs'.wsort m' hb'
    (ArrLensOk.cons (hl' .watch_vec (by decide))
      (ArrLensOk.cons (hl' .watch_stk (by decide))
        (ArrLensOk.cons (hl' .wsort (by decide)) ArrLensOk.nil)))
    hlay' hge1 hpres hm'

public structure BtHdr (h h' : FullHdr) (vs vs' : ArrVals) (tl : BitVec 64) : Prop where
  df : DenseHdrFrame h h'
  al : h'.arena_len = h.arena_len
  wl : h'.wlen = h.wlen
  dm : h'.dense_mode = h.dense_mode
  fl : h'.fuel = h.fuel
  oom : h'.oom = h.oom
  inc : h'.inconsistent = h.inconsistent
  prb : h'.probing = h.probing
  unf : h'.unflushed = h.unflushed
  fr : h'.first_reducible = h.first_reducible
  flags : vs'.flags = vs.flags
  ftr : vs'.frame_trail = vs.frame_trail
  te_le : h'.trail_end.toNat ≤ h.trail_end.toNat
  pr_le : h'.propagated.toNat ≤ h'.trail_end.toNat
  cl_min : h'.cur_level.toNat = min h.cur_level.toNat tl.toNat

public theorem BtHdr.denseBounds {h h' : FullHdr} {vs vs' : ArrVals} {tl : BitVec 64}
    (b : BtHdr h h' vs vs' tl) (hb : DenseHdrBounds h) : DenseHdrBounds h' :=
  denseHdrBounds_of_cfg b.df.cfg hb
    (by have := hb.trail_end_le; have := b.te_le; rw [b.df.cur_vars]; omega)
    b.pr_le b.df.cur_vars b.al b.wl

public theorem backtrack_raw_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : backtrackArrs ⊆ as)
    {hp target_lvl : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hmv : h.max_vars.toNat < 2 ^ 31) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hpr : h.propagated.toNat ≤ h.trail_end.toNat)
    (htlt : target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat)
    (hl : ArrLensOk h as vs) (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hpost : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BtHdr h h' vs vs' target_lvl → ArrLensOk h' as vs' →
      (∀ a ∉ backtrackArrs, vs' a = vs a) →
      ((h.cur_level.toNat ≤ target_lvl.toNat → h' = h ∧ vs' = vs) ∧
       (target_lvl.toNat < h.cur_level.toNat →
         Spec.Backtrack.BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level
           vs.reason vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl
           h'.heap_len h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
           vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
           vs'.trail_pos vs'.heap vs'.pos ∧
         h' = Spec.Backtrack.backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
           h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated target_lvl)) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q () m') :
    Spec.Backtrack.backtrackSpec (hp, target_lvl, ()) m Q X := by
  have hbok : Spec.Backtrack.BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags
      vs.level vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos
      vs.score target_lvl :=
    { cur_vars_le := hcv, max_vars_lt := hmv, trail_end_le := hte, target_lvl_lt := htlt
      vals_len := arrLen_ge hl .values (hsub (by decide)) (Nat.mul_le_mul_left 2 hcv)
      ptgt_len := arrLen_ge hl .phases_target (hsub (by decide)) hcv
      pbst_len := arrLen_ge hl .phases_best (hsub (by decide)) hcv
      fl_len := arrLen_ge hl .flags (hsub (by decide)) hcv
      lvl_len := arrLen_ge hl .level (hsub (by decide)) hcv
      rsns_len := arrLen_ge hl .reason (hsub (by decide)) hcv
      trl_len := arrLen_ge hl .trail (hsub (by decide)) hcv
      tpos_len := arrLen_ge hl .trail_pos (hsub (by decide)) hcv
      qs_len := arrLen_ge hl .q_stamp (hsub (by decide)) hcv
      ftrl_len := arrLen_ge hl .frame_trail (hsub (by decide)) (Nat.le_refl _)
      hp_len := arrLen_ge hl .heap (hsub (by decide)) hcv
      ps_len := arrLen_ge hl .pos (hsub (by decide)) hcv
      sc_len := arrLen_ge hl .score (hsub (by decide)) hcv }
  refine ArrContract.widen_bare
    (Proofs.Backtrack.backtrackC_widen hsub hnd frameCfgStable_emp)
    () h vs R hbok hm ?_ ?_
  · rintro ⟨⟩ hle
    dsimp only [Proofs.Backtrack.backtrackC] at hle
    exact hpost h vs m ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, Nat.le_refl _, hpr, by omega⟩ hl (fun _ _ => rfl)
      ⟨fun _ => ⟨rfl, rfl⟩, fun hlt => by omega⟩ hm
  · rintro ⟨⟩ h' vs' m'
      ⟨hcfg, hnot, ⟨ta', ba', hl', unass', qsi', qss', te', prop', hh', hbp⟩,
        hfl_eq, hqs_eq, hft_eq, hsc_eq⟩ hm'
    subst hh'
    let hbt := Spec.Backtrack.backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vsOut := ArrVals.patch Proofs.Backtrack.backtrackArrs vs vs'
    have hpt_len := hbp.1; have hpb_len := hbp.2.1
    obtain ⟨hvals_len, hlv_len, hrs_len, htrl_len, htp_len, hhp_len, hps_len,
      hte_le', hpr_le', _⟩ := hbp.2.2
    have hl_sub : ArrLensOk hbt Proofs.Backtrack.backtrackArrs vs' :=
      ArrLensOk.cons (hvals_len.trans (hl .values (hsub (by decide)))) <|
      ArrLensOk.cons (hpt_len.trans (hl .phases_target (hsub (by decide)))) <|
      ArrLensOk.cons (hpb_len.trans (hl .phases_best (hsub (by decide)))) <|
      ArrLensOk.cons
        (by change vs'.flags.length = _; rw [hfl_eq]; exact hl .flags (hsub (by decide))) <|
      ArrLensOk.cons (hlv_len.trans (hl .level (hsub (by decide)))) <|
      ArrLensOk.cons (hrs_len.trans (hl .reason (hsub (by decide)))) <|
      ArrLensOk.cons (htrl_len.trans (hl .trail (hsub (by decide)))) <|
      ArrLensOk.cons (htp_len.trans (hl .trail_pos (hsub (by decide)))) <|
      ArrLensOk.cons
        (by change vs'.q_stamp.length = _; rw [hqs_eq]; exact hl .q_stamp (hsub (by decide))) <|
      ArrLensOk.cons
        (by change vs'.frame_trail.length = _; rw [hft_eq];
            exact hl .frame_trail (hsub (by decide))) <|
      ArrLensOk.cons (hhp_len.trans (hl .heap (hsub (by decide)))) <|
      ArrLensOk.cons (hps_len.trans (hl .pos (hsub (by decide)))) <|
      ArrLensOk.cons
        (by change vs'.score.length = _; rw [hsc_eq]; exact hl .score (hsub (by decide)))
        ArrLensOk.nil
    have hl_out : ArrLensOk hbt as vsOut := ArrLensOk.patch hcfg hl hl_sub
    have hun_out : ∀ a ∉ backtrackArrs, vsOut a = vs a := fun _ ha =>
      ArrVals.patch_get_of_not_mem ha
    exact hpost hbt vsOut m'
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, hfl_eq, hft_eq, hte_le', hpr_le',
        by change target_lvl.toNat = min _ _; omega⟩
      hl_out hun_out ⟨fun hge => absurd hge hnot, fun _ => ⟨hbp, rfl⟩⟩ hm'

public theorem backtrack_cw_le {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : backtrackArrs ⊆ as)
    {hp target_lvl : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hmv : h.max_vars.toNat < 2 ^ 31) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hpr : h.propagated.toNat ≤ h.trail_end.toNat)
    (hl : ArrLensOk h as vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hpost : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BtHdr h h' vs vs' target_lvl → ArrLensOk h' as vs' →
      CoreWitnessInv F0 F_cur h' vs' → (∀ a ∉ backtrackArrs, vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' → Q () m') :
    Spec.Backtrack.backtrackSpec (hp, target_lvl, ()) m Q X := by
  refine backtrack_raw_le hnd hsub hmv hcv hte hpr (fun hlt => by have := hw.cur_level_le; omega)
    hl hm fun h' vs' m' bm hl' hun ⟨hle_fn, hlt_fn⟩ hm' => ?_
  have hcw' : CoreWitnessInv F0 F_cur h' vs' := by
    by_cases hle : h.cur_level.toNat ≤ target_lvl.toNat
    · rcases hle_fn hle with ⟨rfl, rfl⟩; exact hw
    · have hlt : target_lvl.toNat < h.cur_level.toNat := by omega
      obtain ⟨hbp, heq⟩ := hlt_fn hlt
      have htl' : h.trail_end.toNat ≤ vs.trail.length := by
        have := hl .trail (hsub (by decide))
        change vs.trail.length = h.max_vars.toNat at this; omega
      have hcl' : h'.cur_level = target_lvl := by rw [heq]; rfl
      exact Proofs.Vivify.coreWitnessInv_of_backtrack hw htl' hlt bm.df.cur_vars bm.al bm.wl
        bm.dm bm.inc hcl' (hun .arena (by decide)) (hun .watch_vec (by decide))
        (hun .watch_stk (by decide)) bm.ftr (by rw [heq] at hbp ⊢; exact hbp)
  exact hpost h' vs' m' bm hl' hcw' hun hm'

end LeanQbe.T.Examples.Kissat.Proofs.Full
