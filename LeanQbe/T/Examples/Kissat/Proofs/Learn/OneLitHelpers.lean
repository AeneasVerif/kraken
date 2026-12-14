/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.InvHelpers
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Shared Helpers for `kissat_one_literal_on_conflict_level` (`Proofs.Learn.OneLitHelpers`)

Small-footprint (`ArrSet` / `FullHdr`) length projections, `OneLitMem` carve/merge/extract
lemmas, backtrack/scan/swap/tail invariants, and `OneLitConflPost` builders for
`OneLitBin.lean` and `OneLitLarge.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Postcondition Alias & Length Projections -/

/-- Postcondition alias matching `Spec.Learn.oneLitConflSpec`. -/
public abbrev OneLitPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ r h' vs' m', OneLitConflPost F0 F_cur h h' vs vs' r → (OneLitMem hp h' vs' ⋆ R) m' →
    Q (r, ()) m'

public theorem OneLitLengthsOk.toBacktrack {h : FullHdr} {vs : ArrVals}
    (hl : OneLitLengthsOk h vs) : BacktrackLengthsOk h vs :=
  ⟨hl.max_vars_lt, hl.cur_vars_le, hl.trail_end_le, hl.propagated_le, hl.values_len, hl.flags_len,
   hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len, hl.frame_trail_len,
   hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_stamp_len,
   hl.score_len⟩

public theorem OneLitLengthsOk.toAssignLvl {h : FullHdr} {vs : ArrVals}
    (hl : OneLitLengthsOk h vs) : AssignLvlLengthsOk h vs :=
  ⟨hl.max_vars_lt, hl.cur_vars_le, hl.trail_end_le, hl.values_len, hl.flags_len, hl.level_len,
   hl.reason_len, hl.trail_len, hl.trail_pos_len, hl.phases_len, hl.q_prev_len, hl.q_next_len,
   hl.q_stamp_len, hl.heap_len_arr, hl.pos_len, hl.score_len⟩

public theorem OneLitLengthsOk.toWatchSort {h : FullHdr} {vs : ArrVals}
    (hl : OneLitLengthsOk h vs) : WatchSortLengthsOk h vs :=
  ⟨hl.max_vars_lt, hl.wcap_lt, hl.cur_vars_le, hl.wlen_le, hl.watch_vec_len, hl.watch_stk_len,
   hl.wsort_len⟩

public theorem oneLitLengths_of_backtrack {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {te' prop' cl' unass' ta' ba' hl' qsi' qss' : BitVec 64}
    {vs vs' : ArrVals} {tlvl : BitVec 64}
    (hlen : OneLitLengthsOk h vs)
    (hp : BacktrackPost F0 F_cur h (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss')
      vs vs' tlvl) :
    OneLitLengthsOk (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs' := by
  have hb := hp.lengths
  have hu := hp.unowned_eq
  exact ⟨hb.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hb.cur_vars_le, hlen.arena_len_le,
    hlen.wlen_le, hb.trail_end_le, hb.propagated_le, hb.values_len, hb.flags_len, hb.level_len,
    hb.reason_len, hb.trail_len, hb.trail_pos_len, hb.frame_trail_len,
    by rw [show vs'.watch_vec = vs.watch_vec from hu .watch_vec (by decide)]
       exact hlen.watch_vec_len,
    by rw [show vs'.arena = vs.arena from hu .arena (by decide)]; exact hlen.arena_len_arr,
    by rw [show vs'.watch_stk = vs.watch_stk from hu .watch_stk (by decide)]
       exact hlen.watch_stk_len,
    by rw [show vs'.phases = vs.phases from hu .phases (by decide)]; exact hlen.phases_len,
    hb.phases_target_len, hb.phases_best_len, hb.heap_len_arr, hb.pos_len, hb.q_stamp_len,
    by rw [show vs'.wsort = vs.wsort from hu .wsort (by decide)]; exact hlen.wsort_len,
    hb.score_len,
    by rw [show vs'.q_prev = vs.q_prev from hu .q_prev (by decide)]; exact hlen.q_prev_len,
    by rw [show vs'.q_next = vs.q_next from hu .q_next (by decide)]; exact hlen.q_next_len⟩

public theorem oneLitLengths_of_assignLvl {h : FullHdr} {vs : ArrVals}
    {lit rsn alvl : BitVec 32} {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hlen : OneLitLengthsOk h vs) (hte_lt : h.trail_end.toNat < h.cur_vars.toNat)
    (hfl : flags'.length = h.max_vars.toNat) (hph : phases'.length = h.max_vars.toNat)
    (hqp : qp'.length = h.max_vars.toNat) (hqn : qn'.length = h.max_vars.toNat)
    (hhp : hp'.length = h.max_vars.toNat) (hps : ps'.length = h.max_vars.toNat) :
    OneLitLengthsOk (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl')
      (assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases') := by
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hlen.cur_vars_le
  have hte1 : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := bv64_add1_toNat (by omega)
  exact ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
    hlen.wlen_le, by change (h.trail_end + 1#64).toNat ≤ h.cur_vars.toNat; rw [hte1]; omega,
    by change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat; rw [hte1]
       have := hlen.propagated_le; omega,
    by change ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8).length =
         2 * h.max_vars.toNat; simp [hlen.values_len],
    hfl,
    by change (vs.level.set (lit.toNat / 2) alvl).length = h.max_vars.toNat
       simp [hlen.level_len],
    by change (vs.reason.set (lit.toNat / 2) _).length = h.max_vars.toNat
       simp [hlen.reason_len],
    by change (vs.trail.set h.trail_end.toNat lit).length = h.max_vars.toNat
       simp [hlen.trail_len],
    by change (vs.trail_pos.set (lit.toNat / 2) _).length = h.max_vars.toNat
       simp [hlen.trail_pos_len],
    hlen.frame_trail_len, hlen.watch_vec_len, hlen.arena_len_arr, hlen.watch_stk_len, hph,
    hlen.phases_target_len, hlen.phases_best_len, hhp, hps,
    hlen.q_stamp_len, hlen.wsort_len, hlen.score_len, hqp, hqn⟩

public theorem oneLitLengths_of_defrag {h : FullHdr} {vs : ArrVals}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hlen : OneLitLengthsOk h vs)
    (hws : WatchSortLengthsOk (defragHdr h wlen')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }) :
    OneLitLengthsOk (defragHdr h wlen')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
  ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
   hws.wlen_le, hlen.trail_end_le, hlen.propagated_le, hlen.values_len, hlen.flags_len,
   hlen.level_len, hlen.reason_len, hlen.trail_len, hlen.trail_pos_len, hlen.frame_trail_len,
   hws.watch_vec_len, hlen.arena_len_arr, hws.watch_stk_len, hlen.phases_len,
   hlen.phases_target_len, hlen.phases_best_len, hlen.heap_len_arr, hlen.pos_len, hlen.q_stamp_len,
   hws.wsort_len, hlen.score_len, hlen.q_prev_len, hlen.q_next_len⟩

public theorem oneLitLengths_of_pushWatch {h : FullHdr} {vs : ArrVals}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hlen : OneLitLengthsOk h vs)
    (hws : WatchSortLengthsOk (pushWatchHdr h wlen' wu')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }) :
    OneLitLengthsOk (pushWatchHdr h wlen' wu')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
  ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
   hws.wlen_le, hlen.trail_end_le, hlen.propagated_le, hlen.values_len, hlen.flags_len,
   hlen.level_len, hlen.reason_len, hlen.trail_len, hlen.trail_pos_len, hlen.frame_trail_len,
   hws.watch_vec_len, hlen.arena_len_arr, hws.watch_stk_len, hlen.phases_len,
   hlen.phases_target_len, hlen.phases_best_len, hlen.heap_len_arr, hlen.pos_len, hlen.q_stamp_len,
   hws.wsort_len, hlen.score_len, hlen.q_prev_len, hlen.q_next_len⟩

public theorem oneLitLengths_of_unwatchLarge {h : FullHdr} {vs : ArrVals}
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64}
    (hlen : OneLitLengthsOk h vs)
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat) :
    OneLitLengthsOk (h.set_wusable wu') { vs with watch_vec := wvec', watch_stk := wstk' } :=
  ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
   hlen.wlen_le, hlen.trail_end_le, hlen.propagated_le, hlen.values_len, hlen.flags_len,
   hlen.level_len, hlen.reason_len, hlen.trail_len, hlen.trail_pos_len, hlen.frame_trail_len,
   hwv, hlen.arena_len_arr, hws, hlen.phases_len, hlen.phases_target_len, hlen.phases_best_len,
   hlen.heap_len_arr, hlen.pos_len, hlen.q_stamp_len, hlen.wsort_len, hlen.score_len,
   hlen.q_prev_len, hlen.q_next_len⟩

public theorem oneLitLengths_with_oom {h : FullHdr} {vs : ArrVals}
    (hlen : OneLitLengthsOk h vs) (v : BitVec 64) : OneLitLengthsOk (h.set_oom v) vs :=
  ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
   hlen.wlen_le, hlen.trail_end_le, hlen.propagated_le, hlen.values_len, hlen.flags_len,
   hlen.level_len, hlen.reason_len, hlen.trail_len, hlen.trail_pos_len, hlen.frame_trail_len,
   hlen.watch_vec_len, hlen.arena_len_arr, hlen.watch_stk_len, hlen.phases_len,
   hlen.phases_target_len, hlen.phases_best_len, hlen.heap_len_arr, hlen.pos_len, hlen.q_stamp_len,
   hlen.wsort_len, hlen.score_len, hlen.q_prev_len, hlen.q_next_len⟩

public theorem oneLitLengths_with_arena {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)}
    (hlen : OneLitLengthsOk h vs) (har : ar'.length = h.arena_cap.toNat) :
    OneLitLengthsOk h { vs with arena := ar' } :=
  ⟨hlen.max_vars_lt, hlen.arena_cap_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.arena_len_le,
   hlen.wlen_le, hlen.trail_end_le, hlen.propagated_le, hlen.values_len, hlen.flags_len,
   hlen.level_len, hlen.reason_len, hlen.trail_len, hlen.trail_pos_len, hlen.frame_trail_len,
   hlen.watch_vec_len, har, hlen.watch_stk_len, hlen.phases_len, hlen.phases_target_len,
   hlen.phases_best_len, hlen.heap_len_arr, hlen.pos_len, hlen.q_stamp_len, hlen.wsort_len,
   hlen.score_len, hlen.q_prev_len, hlen.q_next_len⟩

/-! ## 2. `OneLitMem` Array Extraction & Sub-Footprint Carve / Merge -/

public theorem oneLitMem_extract_level {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.level vs.level ⋆
      (ArrSet h (oneLitArrays.erase .level) vs ⋆ R)) m :=
  arrSet_extract_mem (by decide : ArrayFieldTag.level ∈ oneLitArrays) hm

public theorem oneLitMem_repack_level {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.level vs.level ⋆
      (ArrSet h (oneLitArrays.erase .level) vs ⋆ R)) m) :
    (OneLitMem hp h vs ⋆ R) m := by
  dsimp only [OneLitMem]
  rw [ArrSet.extract (by decide : ArrayFieldTag.level ∈ oneLitArrays)]
  simp only [sep_assoc] at hm ⊢
  exact hm

public theorem oneLitMem_extract_reason {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.reason vs.reason ⋆
      (ArrSet h (oneLitArrays.erase .reason) vs ⋆ R)) m :=
  arrSet_extract_mem (by decide : ArrayFieldTag.reason ∈ oneLitArrays) hm

public theorem oneLitMem_extract_arena_level {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
      (ArrSet h ((oneLitArrays.erase .arena).erase .level) vs ⋆ R)) m := by
  have h1 := arrSet_extract_mem (by decide : ArrayFieldTag.arena ∈ oneLitArrays) hm
  have h2 : ((Eq (h.At hp) ⋆ arrAtom h .arena vs) ⋆
      ArrSet h (oneLitArrays.erase .arena) vs ⋆ R) m := by
    simp only [sep_assoc] at h1 ⊢; exact h1
  have h3 := arrSet_extract_mem (by decide : ArrayFieldTag.level ∈ oneLitArrays.erase .arena) h2
  simp only [sep_assoc] at h3 ⊢
  exact h3

public theorem oneLitMem_repack_arena_level {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i32) h.level vs.level ⋆
      (ArrSet h ((oneLitArrays.erase .arena).erase .level) vs ⋆ R)) m') :
    (OneLitMem hp h { vs with arena := ar' } ⋆ R) m' := by
  have hvs_eq : vs.set .arena ar' = { vs with arena := ar' } := rfl
  have hnin : ArrayFieldTag.arena ∉ (oneLitArrays.erase .arena).erase .level := by decide
  have hrem : ArrSet h ((oneLitArrays.erase .arena).erase .level) vs =
      ArrSet h ((oneLitArrays.erase .arena).erase .level) (vs.set .arena ar') :=
    (ArrSet.set_of_not_mem hnin ar').symm
  rw [hrem] at hm'
  have h1 : ((Eq (h.At hp) ⋆ arrAtom h .arena (vs.set .arena ar')) ⋆
      arrAtom h .level (vs.set .arena ar') ⋆
      (ArrSet h ((oneLitArrays.erase .arena).erase .level) (vs.set .arena ar') ⋆ R)) m' := by
    simp only [sep_assoc] at hm' ⊢; exact hm'
  have h2 : ((Eq (h.At hp) ⋆ arrAtom h .arena (vs.set .arena ar')) ⋆
      ArrSet h (oneLitArrays.erase .arena) (vs.set .arena ar') ⋆ R) m' := by
    rw [ArrSet.extract (by decide : ArrayFieldTag.level ∈ oneLitArrays.erase .arena)]
    simp only [sep_assoc] at h1 ⊢; exact h1
  have h3 : (Eq (h.At hp) ⋆ ArrSet h oneLitArrays (vs.set .arena ar') ⋆ R) m' := by
    rw [ArrSet.extract (by decide : ArrayFieldTag.arena ∈ oneLitArrays)]
    simp only [sep_assoc] at h2 ⊢; exact h2
  rw [← hvs_eq]; exact h3

public theorem oneLitMem_carve_bt {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h backtrackArrays vs ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ backtrackArrays)) vs ⋆ R)) m :=
  arrSet_carve_mem backtrackArrays_subset_oneLit oneLitArrays_nodup backtrackArrays_nodup hm

public theorem oneLitMem_merge_bt {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ backtrackArrays → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' backtrackArrays vs' ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ backtrackArrays)) vs ⋆ R)) m') :
    (OneLitMem hp h' vs' ⋆ R) m' :=
  arrSet_merge_mem backtrackArrays_subset_oneLit oneLitArrays_nodup backtrackArrays_nodup
    hcfg hun hm'

public theorem oneLitMem_carve_assign {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h assignLvlArrays vs ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ assignLvlArrays)) vs ⋆ R)) m :=
  arrSet_carve_mem assignLvlArrays_subset_oneLit oneLitArrays_nodup assignLvlArrays_nodup hm

public theorem oneLitMem_merge_assign {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {lit rsn alvl : BitVec 32} {flags' qp' qn' hp' ps' : List (BitVec 32)}
    {phases' : List (BitVec 8)} {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆
      ArrSet h' assignLvlArrays
        (assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases') ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ assignLvlArrays)) vs ⋆ R)) m') :
    (OneLitMem hp h'
      (assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases') ⋆ R) m' := by
  refine arrSet_merge_mem assignLvlArrays_subset_oneLit oneLitArrays_nodup assignLvlArrays_nodup
    hcfg (fun a ha => ?_) hm'
  cases a <;> first | rfl | exact absurd (by decide) ha

public theorem oneLitMem_carve_wsort {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h watchSortArrays vs ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ watchSortArrays)) vs ⋆ R)) m :=
  arrSet_carve_mem watchSortArrays_subset_oneLit oneLitArrays_nodup watchSortArrays_nodup hm

public theorem oneLitMem_merge_wsort {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {wvec' wstk' wsort' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆
      ArrSet h' watchSortArrays
        { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ watchSortArrays)) vs ⋆ R)) m') :
    (OneLitMem hp h'
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } ⋆ R) m' := by
  refine arrSet_merge_mem watchSortArrays_subset_oneLit oneLitArrays_nodup watchSortArrays_nodup
    hcfg (fun a ha => ?_) hm'
  cases a <;> first | rfl | exact absurd (by decide) ha

public theorem oneLitMem_carve_unw {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OneLitMem hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h unwatchLargeArrays vs ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ unwatchLargeArrays)) vs ⋆ R)) m :=
  arrSet_carve_mem unwatchLargeArrays_subset_oneLit oneLitArrays_nodup
    unwatchLargeArrays_nodup hm

public theorem oneLitMem_merge_unw {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {wvec' wstk' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆
      ArrSet h' unwatchLargeArrays { vs with watch_vec := wvec', watch_stk := wstk' } ⋆
      (ArrSet h (oneLitArrays.filter (· ∉ unwatchLargeArrays)) vs ⋆ R)) m') :
    (OneLitMem hp h' { vs with watch_vec := wvec', watch_stk := wstk' } ⋆ R) m' := by
  refine arrSet_merge_mem unwatchLargeArrays_subset_oneLit oneLitArrays_nodup
    unwatchLargeArrays_nodup hcfg (fun a ha => ?_) hm'
  cases a <;> first | rfl | exact absurd (by decide) ha

/-! ## 3. Core Invariant Conversions & Backtrack Packaging -/

public theorem LearnSparseCoreInvW.toCut {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnSparseCoreInvW F0 F_cur h vs) :
    LearnCutCoreInvW F0 F_cur h.trail_end.toNat h vs :=
  { hw.toLearnOtfsCoreInvW with
    cut_le := Nat.le_refl _
    reason_inv_cut := hw.reason_inv
    reason_lit_mem_cut := hw.reason_lit_mem }

public theorem LearnConflictOkW.toCut {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnOtfsCoreInvW F0 F_cur h vs)
    (hcur : 0 < h.cur_level.toNat) (hcf : LearnConflictOkW F_cur h vs) :
    LearnConflictOkCut F_cur h.trail_end.toNat h vs := by
  refine ⟨hcf, ?_⟩
  rcases hcf with ⟨hbin, h0lt, h1lt, hf0, hf1, _⟩ | ⟨hct2, href, hng, hf⟩
  · simp only [hbin, ↓reduceIte]
    exact ⟨fun hl0 => hw.vals_pos_on_trail _ (nat_xor1_lt h0lt)
        ((hw.vals_neg_iff _ h0lt).mp hf0) (by rw [nat_xor1_div2, hl0]; exact hcur),
      fun hl1 => hw.vals_pos_on_trail _ (nat_xor1_lt h1lt)
        ((hw.vals_neg_iff _ h1lt).mp hf1) (by rw [nat_xor1_div2, hl1]; exact hcur)⟩
  · have hne : h.confl_type ≠ 1#64 := by rw [hct2]; decide
    simp only [hne, ↓reduceIte]
    intro l hl hll
    have hlt := hw.arena.lits_lt _ href hng l hl
    exact hw.vals_pos_on_trail _ (nat_xor1_lt hlt)
      ((hw.vals_neg_iff l hlt).mp (hf l hl)) (by rw [nat_xor1_div2, hll]; exact hcur)

public theorem oneLit_otfs_with_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnOtfsCoreInvW F0 F_cur h vs) (v : BitVec 64)
    (hv : v ≠ 0#64 := by decide) :
    LearnOtfsCoreInvW F0 F_cur (h.set_oom v) vs :=
  { hw with
    arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term, hw.arena.lits_lt,
      hw.arena.entails⟩
    watches := sparseWatches_of_refs_subset hw.watches rfl rfl (fun _ r => r)
      hw.watches.srch_ok (fun _ _ h0 => absurd h0 hv) }

public theorem oneLit_cut_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hinc : h'.inconsistent = h.inconsistent)
    (hdm : h'.dense_mode = h.dense_mode) (hal : h'.arena_len = h.arena_len)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (har : vs'.arena = vs.arena) (htrl : vs'.trail = vs.trail) (hvals : vs'.values = vs.values)
    (hlvl : vs'.level = vs.level) (hrsn : vs'.reason = vs.reason)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hsw : SparseWatchesInv F_cur h' vs'.arena vs'.watch_vec vs'.watch_stk) :
    LearnCutCoreInvW F0 F_cur cut h' vs' := by
  have hrefs : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena := by
    simp [arenaClauseRefs, hal, har]
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hinc ▸ hw.inconsistent_sound
      dense_zero := hdm ▸ hw.dense_zero
      arena := ⟨hal ▸ hw.arena.len_ok,
        fun r hr => by rw [hrefs] at hr; rw [hal, har]; exact hw.arena.refs_wf r hr,
        fun r hr hsh => by
          rw [hrefs] at hr; rw [har] at hsh ⊢; rw [hal]; exact hw.arena.shrk_term r hr hsh,
        fun r hr hng => by
          rw [hrefs] at hr; rw [har] at hng ⊢; rw [hcv]; exact hw.arena.lits_lt r hr hng,
        fun r hr hng => by rw [hrefs] at hr; rw [har] at hng ⊢; exact hw.arena.entails r hr hng⟩
      arena_nodup := fun r hr hng => by
        rw [hrefs] at hr; rw [har] at hng ⊢; exact hw.arena_nodup r hr hng
      watches := hsw
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := by rw [hte, htrl, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte, htrl]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv, hvals]; exact hw.vals_domain
      vals_neg_iff := by rw [hcv, hvals]; exact hw.vals_neg_iff
      trail_vals_true := by rw [hte, htrl, hvals]; exact hw.trail_vals_true
      vals_pos_on_trail := by rw [hcv, hte, htrl, hvals, hlvl]; exact hw.vals_pos_on_trail
      vals_lvl_le := by rw [hcv, hcl, hvals, hlvl]; exact hw.vals_lvl_le
      dec_earliest := by rw [hte, htrl, hlvl, hrsn]; exact hw.dec_earliest
      levels_inhabited := by rw [hcl, hte, htrl, hlvl]; exact hw.levels_inhabited
      vals_level0_sound := by rw [hcv, hvals, hlvl]; exact hw.vals_level0_sound
      trail_pos_inv := by rw [hte, htrl, htp]; exact hw.trail_pos_inv
      vals_level0_rsn_none := by rw [hcv, hvals, hlvl, hrsn]; exact hw.vals_level0_rsn_none
      frame_trail_lt := by rw [hcl, hte, hft]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hcl, hft]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl, hft, htrl, hlvl]; exact hw.frame_trail_before_lt
      reason_inv_below := fun idx hi => by
        rw [hte] at hi; dsimp only; rw [hrefs]; simp only [htrl, hvals, hrsn, hlvl, hcl, hcv, har]
        exact hw.reason_inv_below idx hi
      reason_lit_mem_below := fun idx hi => by
        rw [hte] at hi; dsimp only; simp only [htrl, hrsn, hlvl, hcl, har]
        exact hw.reason_lit_mem_below idx hi
      cut_le := hte ▸ hw.cut_le
      reason_inv_cut := fun idx hi => by
        dsimp only; rw [hrefs]; simp only [htrl, hvals, hrsn, hlvl, hcv, har]
        exact hw.reason_inv_cut idx hi
      reason_lit_mem_cut := fun idx hi => by
        dsimp only; simp only [htrl, hrsn, har]; exact hw.reason_lit_mem_cut idx hi }

/-- State invariant after the optional backtrack to `clvl`. -/
public structure OneLitBtInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h1 : FullHdr) (vs vs1 : ArrVals) (cut1 clvl : Nat) : Prop where
  cfg_eq : h.CfgEq h1
  len1 : OneLitLengthsOk h1 vs1
  hw1 : LearnCutCoreInvW F0 F_cur cut1 h1 vs1
  cl1_eq : h1.cur_level.toNat = clvl
  cl_pos : 0 < clvl
  cl_le : clvl ≤ h.cur_level.toNat
  cv_eq : h1.cur_vars = h.cur_vars
  dm_eq : h1.dense_mode = h.dense_mode
  al_eq : h1.arena_len = h.arena_len
  fuel_eq : h1.fuel = h.fuel
  prob_eq : h1.probing = h.probing
  tl_eq : h1.tmp_len = h.tmp_len
  mcl_eq : h1.min_clr_len = h.min_clr_len
  el_eq : h1.extend_len = h.extend_len
  fr_eq : h1.first_reducible = h.first_reducible
  ar_eq : vs1.arena = vs.arena
  wv_eq : vs1.watch_vec = vs.watch_vec
  ws_eq : vs1.watch_stk = vs.watch_stk
  ct_eq : h1.confl_type = h.confl_type
  c0_eq : h1.confl_lit0 = h.confl_lit0
  c1_eq : h1.confl_lit1 = h.confl_lit1
  cr_eq : h1.confl_ref = h.confl_ref
  confl1 : LearnConflictOkCut F_cur cut1 h1 vs1
  vals_keep : ∀ l < 2 * h.cur_vars.toNat,
    (vs.level[l / 2]?.getD 0#32).toNat ≤ clvl →
    vs1.values[l]?.getD 0#8 = vs.values[l]?.getD 0#8
  lvl_keep : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0xFF#8 →
    (vs.level[l / 2]?.getD 0#32).toNat ≤ clvl →
    vs1.level[l / 2]?.getD 0#32 = vs.level[l / 2]?.getD 0#32

public theorem oneLit_after_bt_keep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut clvl : Nat} {h : FullHdr} {vs : ArrVals}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hconfl : LearnConflictOkCut F_cur cut h vs)
    (hcl_pos : 0 < clvl) (hcl_le : clvl ≤ h.cur_level.toNat) (hle : h.cur_level.toNat ≤ clvl) :
    ∃ cut1, OneLitBtInv F0 F_cur h h vs vs cut1 clvl :=
  ⟨cut, rfl, hlen, hw, by omega, hcl_pos, hcl_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, hconfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

public theorem oneLit_after_bt_call {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut clvl : Nat} {h : FullHdr} {te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1 : BitVec 64}
    {vs vs1 : ArrVals} {clvlv : BitVec 64}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hconfl : LearnConflictOkCut F_cur cut h vs)
    (hclv : clvlv.toNat = clvl) (hcl_pos : 0 < clvl) (hcl_lt : clvl < h.cur_level.toNat)
    (hbt_lt : ∀ l,
      (h.confl_type = 1#64 ∧ (l = h.confl_lit0.toNat ∨ l = h.confl_lit1.toNat)) ∨
      (h.confl_type ≠ 1#64 ∧ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat) →
      (vs.level[l / 2]?.getD 0#32).toNat ≤ clvl)
    (hp : BacktrackPost F0 F_cur h (backtrackHdr h te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1)
      vs vs1 clvlv) :
    ∃ cut1, OneLitBtInv F0 F_cur h
      (backtrackHdr h te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1) vs vs1 cut1 clvl := by
  let h1 := backtrackHdr h te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1
  have hcl1 : h1.cur_level.toNat = clvl := by rw [hp.cur_level_eq, hclv]; omega
  have hw1 : LearnSparseCoreInvW F0 F_cur h1 vs1 := hp.sparse_of_otfs (hclv.symm ▸ hcl_lt)
  have har1 : vs1.arena = vs.arena := hp.unowned_eq .arena (by decide)
  have hwv1 : vs1.watch_vec = vs.watch_vec := hp.unowned_eq .watch_vec (by decide)
  have hws1 : vs1.watch_stk = vs.watch_stk := hp.unowned_eq .watch_stk (by decide)
  have hrefs : arenaClauseRefs h1 vs1.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [show h1.arena_len = h.arena_len from rfl, har1]
  have hconfl1 : LearnConflictOkCut F_cur h1.trail_end.toNat h1 vs1 := by
    refine LearnConflictOkW.toCut hw1.toLearnOtfsCoreInvW (hcl1.symm ▸ hcl_pos) ?_
    rcases hconfl.1 with ⟨hbin, h0lt, h1lt, hf0, hf1, hent⟩ | ⟨hct2, href, hng, hf⟩
    · left
      have hf0' : vs1.values[h.confl_lit0.toNat]?.getD 0#8 = 0xFF#8 := by
        rw [hp.vals_eq _ h0lt, hclv, ite_eq_left (hbt_lt _ (Or.inl ⟨hbin, Or.inl rfl⟩)), hf0]
      have hf1' : vs1.values[h.confl_lit1.toNat]?.getD 0#8 = 0xFF#8 := by
        rw [hp.vals_eq _ h1lt, hclv, ite_eq_left (hbt_lt _ (Or.inl ⟨hbin, Or.inr rfl⟩)), hf1]
      exact ⟨hbin, h0lt, h1lt, hf0', hf1', hent⟩
    · right
      have hne1 : h.confl_type ≠ 1#64 := by rw [hct2]; decide
      refine ⟨hct2, by rw [hrefs]; exact href, by rw [har1]; exact hng, fun l hl => ?_⟩
      rw [har1] at hl
      have hllt := hw.arena.lits_lt _ href hng l hl
      rw [hp.vals_eq l hllt, hclv, ite_eq_left (hbt_lt l (Or.inr ⟨hne1, hl⟩)), hf l hl]
  refine ⟨h1.trail_end.toNat, rfl, oneLitLengths_of_backtrack hlen hp,
    LearnSparseCoreInvW.toCut hw1, hcl1, hcl_pos,
    Nat.le_of_lt hcl_lt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har1, hwv1, hws1, rfl,
    rfl, rfl, rfl, hconfl1,
    fun l hl hle => by rw [hp.vals_eq l hl, hclv, ite_eq_left hle],
    fun l hl _ hle => by
      have hv_lt : l / 2 < h.cur_vars.toNat := by omega
      exact hp.lvl_keep (l / 2) hv_lt (hclv.symm ▸ hle)⟩

/-! ## 4. Shared Tail Assign (`return 1`) Postcondition Builder -/

/-- Precondition package for the shared `assign_at_level` + `return 1` tail. -/
public structure OneLitTailPre (F0 : CNF Nat) (F_cur : List (List Nat))
    (h hb : FullHdr) (vs vsb : ArrVals) (cut1 clvl jlvl : Nat) (forced rsn : BitVec 32) : Prop
    where
  cfg_eq : h.CfgEq hb
  len : OneLitLengthsOk hb vsb
  hw : LearnCutCoreInvW F0 F_cur cut1 hb vsb
  cl_eq : hb.cur_level.toNat = clvl
  cl_le : clvl ≤ h.cur_level.toNat
  cv_eq : hb.cur_vars = h.cur_vars
  al_eq : hb.arena_len = h.arena_len
  fuel_eq : hb.fuel = h.fuel
  prob_eq : hb.probing = h.probing
  tl_eq : hb.tmp_len = h.tmp_len
  mcl_eq : hb.min_clr_len = h.min_clr_len
  el_eq : hb.extend_len = h.extend_len
  fr_eq : hb.first_reducible = h.first_reducible
  refs_eq : arenaClauseRefs hb vsb.arena = arenaClauseRefs h vs.arena
  forced_lt : forced.toNat < 2 * hb.cur_vars.toNat
  forced_lvl : (vsb.level[forced.toNat / 2]?.getD 0#32).toNat = clvl
  rsn_ne : rsn ≠ 0xFFFFFFFF#32
  rsn_pre :
    if (rsn &&& 0x80000000#32) ≠ 0#32 then
      let ot := (rsn &&& 0x7FFFFFFF#32).toNat
      ot < 2 * hb.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat, ot]) ∧
      vsb.values[ot]?.getD 0#8 = 0xFF#8 ∧ (vsb.level[ot / 2]?.getD 0#32).toNat ≤ jlvl
    else
      rsn.toNat ∈ arenaClauseRefs hb vsb.arena ∧
      arenaClauseGarb vsb.arena rsn.toNat = false ∧
      forced.toNat ∈ arenaClauseLits vsb.arena rsn.toNat ∧
      ∀ q ∈ arenaClauseLits vsb.arena rsn.toNat,
        q = forced.toNat ∨ (vsb.values[q]?.getD 0#8 = 0xFF#8 ∧
          (vsb.level[q / 2]?.getD 0#32).toNat ≤ jlvl)

public theorem oneLit_assign_ret1_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2 : BitVec 64}
    {vs vs1 vs2 : ArrVals} {cut1 clvl jlvl : Nat} {forced rsn : BitVec 32}
    {jlvlv nlvl unass3 unfl3 qsi3 qss3 qf3 ql3 hl3 : BitVec 64}
    {flags3 qp3 qn3 hp3 ps3 : List (BitVec 32)} {phases3 : List (BitVec 8)}
    (hpre : OneLitTailPre F0 F_cur h h1 vs vs1 cut1 clvl jlvl forced rsn)
    (hjv : jlvlv.toNat = jlvl) (hjl_le : jlvl ≤ nlvl.toNat) (hnl_lt : nlvl.toNat < clvl)
    (hbt : BacktrackPost F0 F_cur h1 (backtrackHdr h1 te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2)
      vs1 vs2 nlvl)
    (hfl3 : flags3.length = h1.max_vars.toNat) (hph3 : phases3.length = h1.max_vars.toNat)
    (hqp3 : qp3.length = h1.max_vars.toNat) (hqn3 : qn3.length = h1.max_vars.toNat)
    (hhp3 : hp3.length = h1.max_vars.toNat) (hps3 : ps3.length = h1.max_vars.toNat) :
    let h2 := backtrackHdr h1 te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2
    let alvl := jlvlv.setWidth 32
    let h3 := assignLvlDeactHdr h2 unass3 unfl3 qsi3 qss3 qf3 ql3 hl3
    let vs3 := assignLvlDeactArrVals h2 vs2 forced rsn alvl flags3 qp3 qn3 hp3 ps3 phases3
    (¬ (h2.cur_vars.toNat ≤ forced.toNat / 2 ∨ h2.max_vars.toNat ≤ h2.trail_end.toNat ∨
      vs2.values[forced.toNat]?.getD 0#8 ≠ 0#8)) ∧
    OneLitConflPost F0 F_cur h h3 vs vs3 1#64 := by
  intro h2 alvl h3 vs3
  have hmv := hpre.len.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hpre.len.cur_vars_le
  have hcl2 : h2.cur_level.toNat = nlvl.toNat := by rw [hbt.cur_level_eq, hpre.cl_eq]; omega
  have hlen2 : OneLitLengthsOk h2 vs2 := oneLitLengths_of_backtrack hpre.len hbt
  have hw2 : LearnSparseCoreInvW F0 F_cur h2 vs2 :=
    hbt.sparse_of_otfs (by rw [hpre.cl_eq]; exact hnl_lt)
  have har2 : vs2.arena = vs1.arena := hbt.unowned_eq .arena (by decide)
  have hf_un : vs2.values[forced.toNat]?.getD 0#8 = 0#8 := by
    rw [hbt.vals_eq _ hpre.forced_lt, ite_eq_right (by rw [hpre.forced_lvl]; omega)]
  have hte2_lt : h2.trail_end.toNat < h2.cur_vars.toNat :=
    learnOtfs_trail_end_lt_of_unassigned hw2.toLearnOtfsCoreInvW hpre.forced_lt hf_un
  have hng : ¬ (h2.cur_vars.toNat ≤ forced.toNat / 2 ∨ h2.max_vars.toNat ≤ h2.trail_end.toNat ∨
      vs2.values[forced.toNat]?.getD 0#8 ≠ 0#8) :=
    not_or.mpr ⟨Nat.not_le.mpr (Nat.div_lt_of_lt_mul hpre.forced_lt),
      not_or.mpr ⟨Nat.not_le.mpr (Nat.lt_of_lt_of_le hte2_lt hlen2.cur_vars_le),
        fun hc => hc hf_un⟩⟩
  have hcl_lt32 : clvl < 2 ^ 32 := by
    have := hpre.cl_eq; have := hpre.hw.cur_level_le; have := hpre.len.trail_end_le; omega
  have halvl_eq : alvl.toNat = jlvl := by
    rw [BitVec.toNat_setWidth, hjv, Nat.mod_eq_of_lt (by omega)]
  have h_s2_false : ∀ q < 2 * h1.cur_vars.toNat, vs1.values[q]?.getD 0#8 = 0xFF#8 →
      (vs1.level[q / 2]?.getD 0#32).toNat ≤ jlvl →
      ((vs2.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs2.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < h2.trail_end.toNat, (vs2.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs2.level[q / 2]?.getD 0#32).toNat ≤ jlvl := fun q hq hqf hql => by
    have hqf2 : vs2.values[q]?.getD 0#8 = 0xFF#8 := by
      rw [hbt.vals_eq q hq, ite_eq_left (by omega), hqf]
    have hlv := hbt.lvl_keep (q / 2) (Nat.div_lt_of_lt_mul hq) (by omega)
    have hql2 : (vs2.level[q / 2]?.getD 0#32).toNat ≤ jlvl := by rw [hlv]; exact hql
    rcases Nat.eq_zero_or_pos (vs2.level[q / 2]?.getD 0#32).toNat with hz | hp
    · exact Or.inl ⟨hz, hqf2⟩
    · have hlv_neg : 0 < (vs2.level[(q ^^^ 1) / 2]?.getD 0#32).toNat := by
        rwa [nat_xor1_div2]
      obtain ⟨m, hm, hmeq⟩ := hw2.vals_pos_on_trail _ (nat_xor1_lt hq)
        ((hw2.vals_neg_iff _ hq).mp hqf2) hlv_neg
      exact Or.inr ⟨m, hm, hmeq, hql2⟩
  have h_s2_l0 : ∀ q < 2 * h1.cur_vars.toNat, vs1.values[q]?.getD 0#8 = 0xFF#8 →
      (vs1.level[q / 2]?.getD 0#32).toNat ≤ 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) := fun q hq hqf hql => by
    have hqf2 : vs2.values[q]?.getD 0#8 = 0xFF#8 := by
      rw [hbt.vals_eq q hq, ite_eq_left (by omega), hqf]
    have hlv0 : (vs2.level[q / 2]?.getD 0#32).toNat = 0 := by
      have hlv := hbt.lvl_keep (q / 2) (Nat.div_lt_of_lt_mul hq) (by omega)
      rw [hlv]; omega
    exact hw2.vals_level0_sound _ (nat_xor1_lt hq) ((hw2.vals_neg_iff _ hq).mp hqf2)
      (by rw [nat_xor1_div2]; exact hlv0)
  have hrsn_pre := hpre.rsn_pre
  have hrefs2 : arenaClauseRefs h2 vs2.arena = arenaClauseRefs h1 vs1.arena := by
    unfold arenaClauseRefs; rw [show h2.arena_len = h1.arena_len from rfl, har2]
  have hl0 : alvl = 0#32 → (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat]) := by
    intro ha0
    have hj0 : jlvl = 0 := by rw [← halvl_eq, ha0]; rfl
    subst hj0
    by_cases hbin : (rsn &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hbin] at hrsn_pre; obtain ⟨hot_lt, hent, hot_f, hot_lv⟩ := hrsn_pre
      exact entails_of_mem_or_false hent fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        exact hl.elim (fun he => he ▸ Or.inl List.mem_cons_self) fun he =>
          Or.inr (he ▸ h_s2_l0 _ hot_lt hot_f hot_lv)
    · rw [ite_eq_right hbin] at hrsn_pre; obtain ⟨h1r, h2g, _, h4⟩ := hrsn_pre
      have h1r' : rsn.toNat ∈ arenaClauseRefs h2 vs2.arena := hrefs2.symm ▸ h1r
      have h2g' : arenaClauseGarb vs2.arena rsn.toNat = false := har2.symm ▸ h2g
      exact entails_of_mem_or_false (hw2.arena.entails rsn.toNat h1r' h2g') fun q hq => by
        have hq1 : q ∈ arenaClauseLits vs1.arena rsn.toNat := by simpa [har2] using hq
        rcases h4 q hq1 with rfl | ⟨hqf, hql⟩
        · exact Or.inl List.mem_cons_self
        · exact Or.inr (h_s2_l0 q (hw2.arena.lits_lt _ h1r' h2g' q hq) hqf hql)
  have hrsn2 : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h2.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [forced.toNat, ot]) ∧
        (((vs2.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs2.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h2.trail_end.toNat, (vs2.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs2.level[ot / 2]?.getD 0#32).toNat ≤ alvl.toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h2 vs2.arena ∧
        arenaClauseGarb vs2.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs2.arena rsn.toNat,
          q = forced.toNat ∨
          ((vs2.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs2.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h2.trail_end.toNat, (vs2.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs2.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat := by
    intro _ _; rw [halvl_eq]
    by_cases hbin : (rsn &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hbin] at hrsn_pre ⊢; obtain ⟨hot_lt, hent, hot_f, hot_lv⟩ := hrsn_pre
      exact ⟨hot_lt, hent, h_s2_false _ hot_lt hot_f hot_lv⟩
    · rw [ite_eq_right hbin] at hrsn_pre ⊢; obtain ⟨h1r, h2g, _, h4⟩ := hrsn_pre
      have h1r' : rsn.toNat ∈ arenaClauseRefs h2 vs2.arena := hrefs2.symm ▸ h1r
      have h2g' : arenaClauseGarb vs2.arena rsn.toNat = false := har2.symm ▸ h2g
      refine ⟨h1r', h2g', fun q hq => ?_⟩
      have hq1 : q ∈ arenaClauseLits vs1.arena rsn.toNat := by simpa [har2] using hq
      exact (h4 q hq1).elim Or.inl fun ⟨hqf, hql⟩ =>
        Or.inr (h_s2_false q (hw2.arena.lits_lt _ h1r' h2g' q hq) hqf hql)
  have hrsn_mem2 : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      forced.toNat ∈ arenaClauseLits vs2.arena rsn.toNat := fun _ _ hlg => by
    rw [ite_eq_right (fun hc => absurd hlg hc)] at hrsn_pre
    simpa [har2] using hrsn_pre.2.2.1
  have hw3 : LearnSparseCoreInvW F0 F_cur h3 vs3 :=
    learnSparse_of_assignLvlDeact
      (chronoAssign_preserves_learnSparse hw2 (OneLitLengthsOk.toAssignLvl hlen2) hpre.forced_lt
        hf_un (by rw [halvl_eq, hcl2]; exact hjl_le) (fun _ => hpre.rsn_ne) hl0 hrsn2 hrsn_mem2)
  have hrefs3 : arenaClauseRefs h3 vs3.arena = arenaClauseRefs h vs.arena := by
    have h1 : arenaClauseRefs h3 vs3.arena = arenaClauseRefs h2 vs2.arena := by
      unfold arenaClauseRefs
      rw [show h3.arena_len = h2.arena_len from rfl, show vs3.arena = vs2.arena from rfl]
    exact h1.trans (hrefs2.trans hpre.refs_eq)
  refine ⟨hng,
    { cfg_eq := hpre.cfg_eq
      lengths := oneLitLengths_of_assignLvl hlen2 hte2_lt hfl3 hph3 hqp3 hqn3 hhp3 hps3
      ret_cases := Or.inr (Or.inl rfl)
      cur_vars_eq := hpre.cv_eq
      arena_len_eq := hpre.al_eq
      fuel_eq := hpre.fuel_eq
      probing_eq := hpre.prob_eq
      tmp_len_eq := hpre.tl_eq
      min_clr_len_eq := hpre.mcl_eq
      extend_len_eq := hpre.el_eq
      cur_level_le := by
        change h2.cur_level.toNat ≤ h.cur_level.toNat; rw [hcl2]; have := hpre.cl_le; omega
      arena_refs_eq := hrefs3
      first_reducible_eq := hpre.fr_eq
      on_20 := fun hc => by cases hc
      on_1 := fun _ => ⟨hw3, by
        change h2.cur_level.toNat < h.cur_level.toNat; rw [hcl2]; have := hpre.cl_le; omega⟩
      on_2 := fun hc => by cases hc
      on_0 := fun hc => by cases hc }⟩

/-! ## 5. Large-Clause Scan & Watch-Swap Helpers -/

/-- Conflict-clause literal scan invariant for `kissat_one_literal_on_conflict_level`. -/
@[expose] public def OneLitScanInv (h : FullHdr) (vs : ArrVals) (cref forcedv : BitVec 32)
    (csz_val i : Nat) (clvlv jlvlv cntv : BitVec 64) : Prop :=
  i ≤ csz_val ∧ clvlv.toNat ≤ h.cur_level.toNat ∧ jlvlv.toNat ≤ h.cur_level.toNat ∧
  cntv.toNat ≤ i ∧
  (i = 0 → clvlv = 0#64 ∧ jlvlv = 0#64 ∧ cntv = 0#64 ∧ forcedv = 0xFFFFFFFF#32) ∧
  (0 < i → 1 ≤ cntv.toNat ∧
    (∀ q < i, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat / 2]?.getD
      0#32).toNat ≤ clvlv.toNat) ∧
    (∃ q < i, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat / 2]?.getD
      0#32).toNat = clvlv.toNat)) ∧
  (0 < i → cntv = 1#64 → ∃ q_f < i,
    forcedv = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32 ∧
    (vs.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat ∧
    (0 < clvlv.toNat → jlvlv.toNat < clvlv.toNat) ∧
    ∀ q' < i, q' ≠ q_f →
      (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD 0#32).toNat / 2]?.getD
        0#32).toNat ≤ jlvlv.toNat)

public theorem oneLit_scan_take_hi {h : FullHdr} {vs : ArrVals} {cref forcedv li : BitVec 32}
    {i : Nat} {clvlv jlvlv cntv ll : BitVec 64}
    (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hi0 : i = 0 → clvlv = 0#64 ∧ jlvlv = 0#64 ∧ cntv = 0#64 ∧ forcedv = 0xFFFFFFFF#32)
    (hipos : 0 < i → 1 ≤ cntv.toNat ∧
      (∀ q < i, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat / 2]?.getD
        0#32).toNat ≤ clvlv.toNat) ∧
      (∃ q < i, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat / 2]?.getD
        0#32).toNat = clvlv.toNat))
    (hli_get : vs.arena[cref.toNat + 3 + i]?.getD 0#32 = li)
    (hll_val : ll.toNat = (vs.level[(vs.arena[cref.toNat + 3 + i]?.getD
      0#32).toNat / 2]?.getD 0#32).toNat)
    (hll_le : ll.toNat ≤ h.cur_level.toNat)
    (hjcond : cntv = 0#64 ∨ (cntv ≠ 0#64 ∧ clvlv.toNat < ll.toNat)) :
    let jl' := if cntv = 0#64 then 0#64 else clvlv
    ll.toNat ≤ h.cur_level.toNat ∧ jl'.toNat ≤ h.cur_level.toNat ∧
    1 ≤ (1#64 : BitVec 64).toNat ∧ (1#64 : BitVec 64).toNat ≤ i + 1 ∧
    (∀ q < i + 1, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD
      0#32).toNat / 2]?.getD 0#32).toNat ≤ ll.toNat) ∧
    (∃ q < i + 1, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD
      0#32).toNat / 2]?.getD 0#32).toNat = ll.toNat) ∧
    ((1#64 : BitVec 64) = 1#64 → ∃ q_f < i + 1,
      li = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32 ∧
      (vs.level[li.toNat / 2]?.getD 0#32).toNat = ll.toNat ∧
      (0 < ll.toNat → jl'.toNat < ll.toNat) ∧
      ∀ q' < i + 1, q' ≠ q_f →
        (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD 0#32).toNat /
          2]?.getD 0#32).toNat ≤ jl'.toNat) := by
  intro jl'
  have hall_i : ∀ q < i + 1, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD
      0#32).toNat / 2]?.getD 0#32).toNat ≤ ll.toNat := fun q hq => by
    by_cases hqi : q = i
    · subst hqi; exact Nat.le_of_eq hll_val.symm
    · rcases hjcond with hc0 | hlt_c
      · cases Nat.eq_zero_or_pos i with
        | inl hi => subst hi; omega
        | inr hip => have := (hipos hip).1; rw [hc0] at this; simp at this
      · have hpi : 0 < i := Nat.lt_of_le_of_ne (Nat.zero_le _) fun he =>
          hlt_c.1 (hi0 he.symm).2.2.1
        exact Nat.le_trans ((hipos hpi).2.1 q (by omega)) (Nat.le_of_lt hlt_c.2)
  refine ⟨hll_le, by dsimp only [jl']; split; simp; exact hcl_le, Nat.le_refl 1,
    Nat.le_trans (by decide) (Nat.le_add_left 1 i), hall_i,
    ⟨i, Nat.lt_succ_self i, by rw [← hll_val]⟩, fun _ => ⟨i, Nat.lt_succ_self i,
      hli_get.symm, by rw [← hli_get]; exact hll_val.symm, fun _ => ?_, fun q' hq' _ => ?_⟩⟩
  · dsimp only [jl']; split; simp [‹0 < ll.toNat›]; exact (hjcond.resolve_left ‹_›).2
  · dsimp only [jl']; split
    · rename_i hc0; cases Nat.eq_zero_or_pos i with
      | inl hi => subst hi; omega
      | inr hip => have := (hipos hip).1; rw [hc0] at this; simp at this
    · rename_i hne0
      have hpi : 0 < i := Nat.lt_of_le_of_ne (Nat.zero_le _) fun he =>
        hne0 (hi0 he.symm).2.2.1
      exact (hipos hpi).2.1 q' (by omega)

public theorem oneLit_scan_lits_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut csz_val : Nat} {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hcr_ref : h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena)
    (hcr_ng : arenaClauseGarb vs.arena h.confl_ref.toNat = false)
    (hcr_f : ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hcsz_val : csz_val = arenaClauseSize vs.arena cref.toNat)
    (hcsz_bd : cref.toNat + 3 + csz_val ≤ h.arena_len.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) :
    ∀ q < csz_val,
      let l := vs.arena[cref.toNat + 3 + q]?.getD 0#32
      l.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ l.toNat < 2 * h.cur_vars.toNat ∧
      (vs.level[l.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := fun q hq => by
  have hm' : (vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat ∈
      arenaClauseLits vs.arena cref.toNat :=
    mem_arenaClauseLits (hcsz_val ▸ hq) (by omega)
  have hlt := hw.arena.lits_lt h.confl_ref.toNat hcr_ref hcr_ng _ (hcref_eq ▸ hm')
  have hlvl_le := hw.vals_lvl_le _ (nat_xor1_lt hlt)
    ((hw.vals_neg_iff _ hlt).mp (hcr_f _ (hcref_eq ▸ hm')))
  rw [nat_xor1_div2] at hlvl_le
  rw [← hcref_eq] at hlt hlvl_le
  exact ⟨hm', hlt, hlvl_le⟩

public theorem oneLit_scan_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut csz_val : Nat} {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hcr_ref : h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena)
    (hcr_ng : arenaClauseGarb vs.arena h.confl_ref.toNat = false)
    (hcr_f : ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hcsz_val : csz_val = arenaClauseSize vs.arena cref.toNat)
    (hall_le : ∀ q < csz_val,
      (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ 0) :
    F0.Unsat := by
  refine unsat_of_level0_large_conflict hw.toLearnOtfsCoreInvW hcr_ref hcr_ng fun l hl => ?_
  obtain ⟨q, hq, _, hql⟩ := arenaClauseLits_mem_iff hl
  rw [← hcref_eq, ← hcsz_val] at hq
  rw [← hcref_eq] at hql
  exact ⟨hcr_f l hl, Nat.eq_zero_of_le_zero (hql ▸ hall_le q hq)⟩

public theorem oneLit_large_bt_lt {csz_val : Nat} {h : FullHdr} {vs : ArrVals}
    {cref : BitVec 32} {clvlv : BitVec 64} (hbin : h.confl_type ≠ 1#64)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hcsz_val : csz_val = arenaClauseSize vs.arena cref.toNat)
    (hall_le : ∀ q < csz_val, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD
      0#32).toNat / 2]?.getD 0#32).toNat ≤ clvlv.toNat) :
    ∀ l, (h.confl_type = 1#64 ∧ (l = h.confl_lit0.toNat ∨ l = h.confl_lit1.toNat)) ∨
        (h.confl_type ≠ 1#64 ∧ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat) →
        (vs.level[l / 2]?.getD 0#32).toNat ≤ clvlv.toNat := fun l hl => by
  rcases hl with ⟨hbad, _⟩ | ⟨_, hmem⟩
  · exact absurd hbad hbin
  · obtain ⟨q, hq, _, hql⟩ := arenaClauseLits_mem_iff hmem
    rw [← hcref_eq, ← hcsz_val] at hq; rw [← hcref_eq] at hql
    rw [← hql]; exact hall_le q hq

/-- Invariant across the 2-iteration `pos < 2` swap + rewatch loop. -/
public structure OneLitPosInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (cut1 csz_val : Nat) (cref : BitVec 32) (clvlv : BitVec 64)
    (h h1 h_cur : FullHdr) (vs vs1 vs_cur : ArrVals) : Prop where
  cfg_eq : h.CfgEq h_cur
  len : OneLitLengthsOk h_cur vs_cur
  hw : LearnCutCoreInvW F0 F_cur cut1 h_cur vs_cur
  lp0 : SparseWatchLargePairs0 h_cur vs_cur
  cv : h_cur.cur_vars = h.cur_vars
  cl : h_cur.cur_level.toNat = clvlv.toNat
  al : h_cur.arena_len = h.arena_len
  fuel : h_cur.fuel = h.fuel
  prob : h_cur.probing = h.probing
  tl : h_cur.tmp_len = h.tmp_len
  mcl : h_cur.min_clr_len = h.min_clr_len
  el : h_cur.extend_len = h.extend_len
  fr : h_cur.first_reducible = h.first_reducible
  vals : vs_cur.values = vs1.values
  lvl : vs_cur.level = vs1.level
  trl : vs_cur.trail = vs1.trail
  te : h_cur.trail_end = h1.trail_end
  ct : h_cur.confl_type = h1.confl_type
  cr : h_cur.confl_ref = h1.confl_ref
  refs_eq : arenaClauseRefs h_cur vs_cur.arena = arenaClauseRefs h vs.arena
  cref_mem : cref.toNat ∈ arenaClauseRefs h_cur vs_cur.arena
  ng : arenaClauseGarb vs_cur.arena cref.toNat = false
  sz : arenaClauseSize vs_cur.arena cref.toNat = csz_val
  lits : ∀ q, q ∈ arenaClauseLits vs_cur.arena cref.toNat ↔
    q ∈ arenaClauseLits vs.arena h.confl_ref.toNat

public theorem oneLit_large_exit0_confl {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {h h1 h_cur : FullHdr} {vs vs1 vs_cur : ArrVals}
    {cref : BitVec 32} {clvlv : BitVec 64}
    (hbin : h.confl_type ≠ 1#64) (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvlv.toNat)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_cur vs vs1 vs_cur) :
    LearnConflictOkCut F_cur cut1 h_cur vs_cur := by
  have hct_ne1 : h_cur.confl_type ≠ 1#64 := by rw [hpi.ct, hobt.ct_eq]; exact hbin
  rcases hobt.confl1 with ⟨hcf1_w, hcf1_cut⟩
  rcases hcf1_w with ⟨hbad, _⟩ | ⟨hct2, _, _, hf1⟩
  · exact absurd (hobt.ct_eq.symm.trans hbad) hbin
  · have hlits_s1 : ∀ l, l ∈ arenaClauseLits vs_cur.arena h_cur.confl_ref.toNat →
        l ∈ arenaClauseLits vs1.arena h1.confl_ref.toNat := by
      intro l hl; rw [hpi.cr, hobt.cr_eq, ← hcref_eq] at hl
      rw [hobt.cr_eq, hobt.ar_eq]; exact (hpi.lits l).mp hl
    refine ⟨Or.inr ⟨hpi.ct.trans hct2, ?_, ?_, fun l hl => ?_⟩, ?_⟩
    · rw [hpi.cr, hobt.cr_eq, ← hcref_eq]; exact hpi.cref_mem
    · rw [hpi.cr, hobt.cr_eq, ← hcref_eq]; exact hpi.ng
    · rw [hpi.vals]; exact hf1 l (hlits_s1 l hl)
    · rw [ite_eq_right hct_ne1]
      rw [ite_eq_right (fun hc => hbin (hobt.ct_eq.symm.trans hc))] at hcf1_cut
      intro l hl hlv; rw [hpi.lvl, hpi.cl, ← hobt.cl1_eq] at hlv
      obtain ⟨m_t, hm_cut, hm_eq⟩ := hcf1_cut l (hlits_s1 l hl) hlv
      exact ⟨m_t, hm_cut, by rw [hpi.trl]; exact hm_eq⟩

public theorem oneLit_large_exit1_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val q_f : Nat} {h h1 h_cur : FullHdr} {vs vs1 vs_cur : ArrVals}
    {cref forcedv : BitVec 32} {clvlv jlvlv : BitVec 64}
    (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvlv.toNat)
    (hcr_f : ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hcsz_val : csz_val = arenaClauseSize vs.arena cref.toNat)
    (hscan_lits : ∀ q < csz_val,
      let l := vs.arena[cref.toNat + 3 + q]?.getD 0#32
      l.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ l.toNat < 2 * h.cur_vars.toNat ∧
      (vs.level[l.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hcl_pos : 0 < clvlv.toNat) (hqf_lt : q_f < csz_val)
    (hfq_eq : forcedv = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32)
    (hfq_lv : (vs.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat)
    (hjl_lt : 0 < clvlv.toNat → jlvlv.toNat < clvlv.toNat)
    (hoth : ∀ q' < csz_val, q' ≠ q_f →
      (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD 0#32).toNat / 2]?.getD
        0#32).toNat ≤ jlvlv.toNat)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_cur vs vs1 vs_cur) :
    forcedv.toNat ∈ arenaClauseLits vs_cur.arena cref.toNat ∧
    (∀ q ∈ arenaClauseLits vs_cur.arena cref.toNat, q = forcedv.toNat ∨
      (vs_cur.values[q]?.getD 0#8 = 0xFF#8 ∧
        (vs_cur.level[q / 2]?.getD 0#32).toNat ≤ jlvlv.toNat)) ∧
    (vs_cur.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat ∧
    forcedv.toNat < 2 * h_cur.cur_vars.toNat := by
  have hforced_m := hscan_lits q_f hqf_lt; rw [← hfq_eq] at hforced_m
  refine ⟨(hpi.lits forcedv.toNat).mpr (hcref_eq ▸ hforced_m.1), fun q hq => ?_, ?_,
    hpi.cv ▸ hforced_m.2.1⟩
  · have hqs := (hpi.lits q).mp hq
    obtain ⟨p, hp, _, hqp⟩ := arenaClauseLits_mem_iff hqs
    rw [← hcref_eq, ← hcsz_val] at hp; rw [← hcref_eq] at hqp
    by_cases hpf : p = q_f
    · left; subst hpf; rw [← hqp, ← hfq_eq]
    · right
      have hq_lt2 : q < 2 * h.cur_vars.toNat := by rw [← hqp]; exact (hscan_lits p hp).2.1
      have hle_j : (vs.level[q / 2]?.getD 0#32).toNat ≤ jlvlv.toNat := by
        rw [← hqp]; exact hoth p hp hpf
      have hql_le : (vs.level[q / 2]?.getD 0#32).toNat ≤ clvlv.toNat :=
        Nat.le_trans hle_j (Nat.le_of_lt (hjl_lt hcl_pos))
      have hqf_s : vs.values[q]?.getD 0#8 = 0xFF#8 := hcr_f q (by
        rw [← hqp]; exact hcref_eq ▸ (hscan_lits p hp).1)
      exact ⟨by rw [hpi.vals, hobt.vals_keep q hq_lt2 hql_le, hqf_s],
        by rw [hpi.lvl, hobt.lvl_keep q hq_lt2 hqf_s hql_le]; exact hle_j⟩
  · rw [hpi.lvl, hobt.lvl_keep _ hforced_m.2.1 (hcr_f _ (hcref_eq ▸ hforced_m.1)) (by omega)]
    exact hfq_lv

public theorem oneLit_swap_arena_inv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val i j : Nat} {cref li lj : BitVec 32} {clvlv : BitVec 64}
    {h h1 h_in : FullHdr} {vs vs1 vs_in : ArrVals}
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hi : i < csz_val) (hj : j < csz_val) (hi2 : i < 2) (hj2 : j < 2)
    (hli : li = vs_in.arena[cref.toNat + 3 + i]?.getD 0#32)
    (hlj : lj = vs_in.arena[cref.toNat + 3 + j]?.getD 0#32) :
    let ar' := (vs_in.arena.set (cref.toNat + 3 + i) lj).set (cref.toNat + 3 + j) li
    OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 { vs_in with arena := ar' } := by
  intro ar'
  obtain ⟨hw', hlp_fn, hrefs', hsz', hng', hperm', _⟩ :=
    swapCl_preserves_learnCutCore
      (by rw [hpi.len.arena_len_arr]; exact hpi.len.arena_len_le) hpi.hw hpi.cref_mem
      (hpi.sz ▸ hi) (hpi.sz ▸ hj) hi2 hj2
  have har_eq : (vs_in.arena.set (cref.toNat + 3 + i)
      (vs_in.arena[cref.toNat + 3 + j]?.getD 0#32)).set (cref.toNat + 3 + j)
      (vs_in.arena[cref.toNat + 3 + i]?.getD 0#32) = ar' := by
    dsimp only [ar']; rw [← hli, ← hlj]
  rw [har_eq] at hw' hlp_fn hrefs' hsz' hng' hperm'
  exact
    { cfg_eq := hpi.cfg_eq
      len := oneLitLengths_with_arena hpi.len (by simp [ar', hpi.len.arena_len_arr])
      hw := hw'
      lp0 := hlp_fn hpi.lp0
      cv := hpi.cv, cl := hpi.cl, al := hpi.al, fuel := hpi.fuel, prob := hpi.prob
      tl := hpi.tl, mcl := hpi.mcl, el := hpi.el, fr := hpi.fr
      vals := hpi.vals, lvl := hpi.lvl, trl := hpi.trl, te := hpi.te, ct := hpi.ct, cr := hpi.cr
      refs_eq := hrefs'.trans hpi.refs_eq
      cref_mem := hrefs'.symm ▸ hpi.cref_mem
      ng := hng'.trans hpi.ng
      sz := hsz'.trans hpi.sz
      lits := fun q => hperm'.mem_iff.trans (hpi.lits q) }

public theorem oneLit_oom2_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {cref : BitVec 32} {clvlv : BitVec 64}
    {h h1 h_in h_w : FullHdr} {vs vs1 vs_in vs_w : ArrVals}
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hcfg_w : h_in.CfgEq h_w)
    (hcv_w : h_w.cur_vars = h_in.cur_vars) (hinc_w : h_w.inconsistent = h_in.inconsistent)
    (hdm_w : h_w.dense_mode = h_in.dense_mode) (hal_w : h_w.arena_len = h_in.arena_len)
    (hcl_w : h_w.cur_level = h_in.cur_level) (hte_w : h_w.trail_end = h_in.trail_end)
    (hfu_w : h_w.fuel = h_in.fuel) (hpr_w : h_w.probing = h_in.probing)
    (htl_w : h_w.tmp_len = h_in.tmp_len) (hmcl_w : h_w.min_clr_len = h_in.min_clr_len)
    (hel_w : h_w.extend_len = h_in.extend_len)
    (hfr_w : h_w.first_reducible = h_in.first_reducible)
    (har_w : vs_w.arena = vs_in.arena) (htrl_w : vs_w.trail = vs_in.trail)
    (hvals_w : vs_w.values = vs_in.values) (hlvl_w : vs_w.level = vs_in.level)
    (hrsn_w : vs_w.reason = vs_in.reason) (htp_w : vs_w.trail_pos = vs_in.trail_pos)
    (hft_w : vs_w.frame_trail = vs_in.frame_trail)
    (hlen_w : OneLitLengthsOk h_w vs_w)
    (hsw_w : SparseWatchesInv F_cur h_w vs_w.arena vs_w.watch_vec vs_w.watch_stk) :
    OneLitConflPost F0 F_cur h (h_w.set_oom 1#64) vs vs_w 2#64 := by
  have hw_w := oneLit_cut_with_watches hpi.hw hcv_w hinc_w hdm_w hal_w hcl_w hte_w har_w htrl_w
    hvals_w hlvl_w hrsn_w htp_w hft_w hsw_w
  exact
    { cfg_eq := hpi.cfg_eq.trans hcfg_w
      lengths := oneLitLengths_with_oom hlen_w 1#64
      ret_cases := Or.inr (Or.inr (Or.inl rfl))
      cur_vars_eq := hcv_w.trans hpi.cv
      arena_len_eq := hal_w.trans hpi.al
      fuel_eq := hfu_w.trans hpi.fuel
      probing_eq := hpr_w.trans hpi.prob
      tmp_len_eq := htl_w.trans hpi.tl
      min_clr_len_eq := hmcl_w.trans hpi.mcl
      extend_len_eq := hel_w.trans hpi.el
      cur_level_le := by
        change h_w.cur_level.toNat ≤ h.cur_level.toNat; rw [hcl_w, hpi.cl]; exact hcl_le
      arena_refs_eq := by
        have h1 : arenaClauseRefs (h_w.set_oom 1#64) vs_w.arena =
            arenaClauseRefs h_in vs_in.arena := by
          simp [arenaClauseRefs, FullHdr.set_oom, hal_w, har_w]
        exact h1.trans hpi.refs_eq
      first_reducible_eq := hfr_w.trans hpi.fr
      on_20 := fun hc => by cases hc
      on_1 := fun hc => by cases hc
      on_2 := fun _ => oneLit_otfs_with_oom hw_w.toLearnOtfsCoreInvW 1#64
      on_0 := fun hc => by cases hc }

/-- Combines watch push on `high_lit`, swap `(pos_n, hp_n)` (`pos_n < 2 ≤ hp_n`), and
`unwatch_large` on `lit_pos` to re-establish `SparseWatchesInv` and `SparseWatchLargePairs0`. -/
public theorem oneLit_push_swap_unw_watches {F_cur : List (List Nat)}
    {h_d h_p : FullHdr} {vs_d : ArrVals}
    {wv_p ws_p wv_u ws_u ar_sw : List (BitVec 32)} {wu_u : BitVec 64}
    {cref lit_pos high_lit oth : BitVec 32} {pos_n hp_n : Nat}
    (hw_d : SparseWatchesInv F_cur h_d vs_d.arena vs_d.watch_vec vs_d.watch_stk)
    (hlp_d : SparseWatchLargePairs0 h_d vs_d)
    (ha_d : ArenaClausesInv F_cur h_d vs_d.arena)
    (hnd_d : ArenaVarsNodup h_d vs_d.arena)
    (hal_bd : h_d.arena_len.toNat ≤ vs_d.arena.length)
    (hdm_d : h_d.dense_mode = 0#64)
    (hcv_p : h_p.cur_vars = h_d.cur_vars) (hal_p : h_p.arena_len = h_d.arena_len)
    (hdm_p : h_p.dense_mode = h_d.dense_mode) (hoom_p : h_p.oom = h_d.oom)
    (hother_p : ∀ l < 2 * h_d.cur_vars.toNat, l ≠ high_lit.toNat →
      watchSize wv_p l = watchSize vs_d.watch_vec l ∧
      ∀ k < watchSize vs_d.watch_vec l,
        ws_p[watchOff wv_p l + k]? = vs_d.watch_stk[watchOff vs_d.watch_vec l + k]?)
    (hsz_p : watchSize wv_p high_lit.toNat = watchSize vs_d.watch_vec high_lit.toNat + 2)
    (hsame_p : ∀ k < watchSize vs_d.watch_vec high_lit.toNat,
      ws_p[watchOff wv_p high_lit.toNat + k]? =
        vs_d.watch_stk[watchOff vs_d.watch_vec high_lit.toNat + k]?)
    (hw0_p : ws_p[watchOff wv_p high_lit.toNat + watchSize vs_d.watch_vec high_lit.toNat]? =
      some (oth &&& 0x7FFFFFFF#32))
    (hw1_p : ws_p[watchOff wv_p high_lit.toNat + watchSize vs_d.watch_vec high_lit.toNat + 1]? =
      some cref)
    (hflag_p : ((oth &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32)
    (hoth_lt : (oth &&& 0x7FFFFFFF#32).toNat < 2 * h_d.cur_vars.toNat)
    (_hhi_lt : high_lit.toNat < 2 * h_d.cur_vars.toNat)
    (hcref_d : cref.toNat ∈ arenaClauseRefs h_d vs_d.arena)
    (hng_d : arenaClauseGarb vs_d.arena cref.toNat = false)
    (hpos_lt2 : pos_n < 2) (hhp_gt1 : 1 < hp_n)
    (hhp_lt : hp_n < arenaClauseSize vs_d.arena cref.toNat)
    (hlit_pos : lit_pos = vs_d.arena[cref.toNat + 3 + pos_n]?.getD 0#32)
    (hhigh : high_lit = vs_d.arena[cref.toNat + 3 + hp_n]?.getD 0#32)
    (har_sw : ar_sw = (vs_d.arena.set (cref.toNat + 3 + pos_n) high_lit).set
      (cref.toNat + 3 + hp_n) lit_pos)
    (hsl_u : SparseWatchSlicesInv F_cur (h_p.set_wusable wu_u) ar_sw wv_u ws_u)
    (hsrch_sw : arenaLargeSrchOk (arenaClauseRefs h_p ar_sw) ar_sw)
    (hrefs_sw : arenaClauseRefs h_p ar_sw = arenaClauseRefs h_d vs_d.arena)
    (_hng_sw : arenaClauseGarb ar_sw cref.toNat = false)
    (hother_sw : ∀ r ∈ arenaClauseRefs h_d vs_d.arena, r ≠ cref.toNat →
      arenaClauseSize ar_sw r = arenaClauseSize vs_d.arena r ∧
      arenaClauseGarb ar_sw r = arenaClauseGarb vs_d.arena r ∧
      arenaClauseLits ar_sw r = arenaClauseLits vs_d.arena r)
    (hsub_u : ∀ l < 2 * h_p.cur_vars.toNat,
      (arenaWatchLargePairs ws_u (watchOff wv_u l) (watchSize wv_u l)).Sublist
        (arenaWatchLargePairs ws_p (watchOff wv_p l) (watchSize wv_p l)))
    (hnot_u : ∀ pr ∈ arenaWatchLargePairs ws_u (watchOff wv_u lit_pos.toNat)
        (watchSize wv_u lit_pos.toNat), pr.2 ≠ cref) :
    let h_u := h_p.set_wusable wu_u
    SparseWatchesInv F_cur h_u ar_sw wv_u ws_u ∧
    SparseWatchLargePairs0 h_u
      { vs_d with arena := ar_sw, watch_vec := wv_u, watch_stk := ws_u } := by
  intro h_u
  have hst_d := Spec.Learn.ArenaClausesInv.toStruct ha_d
  have hwf_c := ha_d.refs_wf cref.toNat hcref_d
  have hbd_c : cref.toNat + 3 + arenaClauseSize vs_d.arena cref.toNat ≤ vs_d.arena.length := by
    have := hwf_c.2.2.1; have := hwf_c.2.2.2.1; omega
  have hrefs_u : arenaClauseRefs h_u ar_sw = arenaClauseRefs h_d vs_d.arena := by
    rw [← hrefs_sw]; rfl
  have hne_hi_pos : high_lit ≠ lit_pos := by
    intro heq
    have hndc := hnd_d cref.toNat hcref_d hng_d
    have hsz_c := hwf_c.2.1
    let xs := (arenaClauseLits vs_d.arena cref.toNat).map (· / 2)
    have hxs_len : xs.length = arenaClauseSize vs_d.arena cref.toNat := by
      simp [xs, arenaClauseLits, List.length_take, List.length_drop]; omega
    change xs.Nodup at hndc
    have hget_pos : xs[pos_n]'(by omega) = lit_pos.toNat / 2 := by
      simp [xs, arenaClauseLits, hlit_pos, List.getElem?_eq_getElem (by
          omega : cref.toNat + 3 + pos_n < vs_d.arena.length)]
    have hget_hp : xs[hp_n]'(by omega) = high_lit.toNat / 2 := by
      simp [xs, arenaClauseLits, hhigh, List.getElem?_eq_getElem (by
          omega : cref.toNat + 3 + hp_n < vs_d.arena.length)]
    have hpos_eq := (List.Nodup.getElem_inj hndc (i := pos_n) (j := hp_n)
      (hi := by omega) (hj := by omega)).mp (by simp only [hget_pos, hget_hp, heq])
    omega
  have hhi_notin_sw : high_lit.toNat ≠ (vs_d.arena[cref.toNat + 3]?.getD 0#32).toNat ∧
      high_lit.toNat ≠ (vs_d.arena[cref.toNat + 4]?.getD 0#32).toNat := by
    have hndc := hnd_d cref.toNat hcref_d hng_d
    have hsz_c := hwf_c.2.1
    let xs := (arenaClauseLits vs_d.arena cref.toNat).map (· / 2)
    have hxs_len : xs.length = arenaClauseSize vs_d.arena cref.toNat := by
      simp [xs, arenaClauseLits, List.length_take, List.length_drop]; omega
    change xs.Nodup at hndc
    have hget0 : xs[0]'(by omega) =
        (vs_d.arena[cref.toNat + 3]?.getD 0#32).toNat / 2 := by
      simp [xs, arenaClauseLits, List.getElem?_eq_getElem (by
          omega : cref.toNat + 3 < vs_d.arena.length)]
    have hget1 : xs[1]'(by omega) =
        (vs_d.arena[cref.toNat + 4]?.getD 0#32).toNat / 2 := by
      simp [xs, arenaClauseLits, List.getElem?_eq_getElem (by
          omega : cref.toNat + 4 < vs_d.arena.length)]
    have hget_hp : xs[hp_n]'(by omega) =
        high_lit.toNat / 2 := by
      simp [xs, arenaClauseLits, hhigh, List.getElem?_eq_getElem (by
          omega : cref.toNat + 3 + hp_n < vs_d.arena.length)]
    constructor <;> intro heq
    · have := (List.Nodup.getElem_inj hndc (i := 0) (j := hp_n)
        (hi := by omega) (hj := by omega)).mp (by simp only [hget0, hget_hp, heq]); omega
    · have := (List.Nodup.getElem_inj hndc (i := 1) (j := hp_n)
        (hi := by omega) (hj := by omega)).mp (by simp only [hget1, hget_hp, heq]); omega
  have hoth_n_keep : ar_sw[cref.toNat + 3 + (pos_n ^^^ 1)]? =
      vs_d.arena[cref.toNat + 3 + (pos_n ^^^ 1)]? := by
    have hx : pos_n ^^^ 1 < 2 := by
      rcases (by omega : pos_n = 0 ∨ pos_n = 1) with rfl | rfl <;> decide
    have hne1 : pos_n ^^^ 1 ≠ pos_n := by
      rcases (by omega : pos_n = 0 ∨ pos_n = 1) with rfl | rfl <;> decide
    rw [har_sw, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have har_sw_pos : (ar_sw[cref.toNat + 3 + pos_n]?.getD 0#32) = high_lit := by
    rw [har_sw, List.getElem?_set_ne (by
        omega), List.getElem?_set_self (by omega), Option.getD_some]
  have hdisj_or : ∀ r ∈ arenaClauseRefs h_d vs_d.arena, r ≠ cref.toNat →
      ar_sw[r + 3]? = vs_d.arena[r + 3]? ∧ ar_sw[r + 4]? = vs_d.arena[r + 4]? := by
    intro r hr hne
    have hr3 := (ha_d.refs_wf r hr).2.1
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := arenaStruct_disjoint hst_d hr hcref_d hlt
      exact ⟨by rw [har_sw, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
        by rw [har_sw, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩
    · have := arenaStruct_disjoint hst_d hcref_d hr hgt
      exact ⟨by rw [har_sw, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
        by rw [har_sw, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩
  have h_gen : ∀ (oom0 : BitVec 64) (hdm_d : h_d.dense_mode = 0#64),
      (∀ l < 2 * h_d.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs h_d vs_d.arena) vs_d.arena oom0 h_d.cur_vars.toNat l
          (arenaWatchLargePairs vs_d.watch_stk (watchOff vs_d.watch_vec l)
            (watchSize vs_d.watch_vec l))) →
      ∀ l < 2 * h_u.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs h_u ar_sw) ar_sw oom0 h_u.cur_vars.toNat l
          (arenaWatchLargePairs ws_u (watchOff wv_u l) (watchSize wv_u l)) := by
    intro oom0 hdm_d hprev_d l hl
    have hl_p : l < 2 * h_p.cur_vars.toNat := by simpa [h_u, FullHdr.set_wusable] using hl
    have hl_d : l < 2 * h_d.cur_vars.toNat := hcv_p ▸ hl_p
    have hsub_l := hsub_u l hl_p
    obtain ⟨hnd_d_l, hall_d_l⟩ := hprev_d l hl_d
    by_cases hll_hi : l = high_lit.toNat
    · subst hll_hi
      have hslice_p := sparseWatchSlice_relocate (h' := h_p) (ar' := vs_d.arena)
        (by rw [hcv_p]; exact Nat.le_refl _) (fun r hr => by
            simpa [arenaClauseRefs, hal_p] using hr)
        (p := watchOff vs_d.watch_vec high_lit.toNat) (p' := watchOff wv_p high_lit.toNat)
        hsame_p (hw_d.slices high_lit.toNat hl_d)
      have heq_p : arenaWatchLargePairs ws_p (watchOff wv_p high_lit.toNat)
        (watchSize wv_p high_lit.toNat) =
          arenaWatchLargePairs vs_d.watch_stk (watchOff vs_d.watch_vec high_lit.toNat)
            (watchSize vs_d.watch_vec high_lit.toNat) ++ [(oth &&& 0x7FFFFFFF#32, cref)] := by
        rw [hsz_p, arenaWatchLargePairs_append_pair hslice_p hw0_p hw1_p hflag_p,
          arenaWatchLargePairs_congr_slice hsame_p]
      have hlp_hi_0 := (hlp_d hdm_d high_lit.toNat hl_d).2
      have hnot_hi : cref.toNat ∉ (arenaWatchLargePairs vs_d.watch_stk
          (watchOff vs_d.watch_vec high_lit.toNat) (watchSize vs_d.watch_vec high_lit.toNat)).map
            (·.2.toNat) := by
        intro hm
        rcases List.mem_map.mp hm with ⟨pr, hpr, hpeq⟩
        have hp_c := hlp_hi_0 pr hpr
        have heq34 := hp_c.2.2 rfl (by
            unfold arenaClauseGarb arenaHdr at hng_d; simpa [hpeq] using hng_d)
        rw [hpeq] at heq34
        rcases heq34 with h3 | h4
        · exact hhi_notin_sw.1 h3.symm
        · exact hhi_notin_sw.2 h4.symm
      have hnd_p : ((arenaWatchLargePairs ws_p (watchOff wv_p high_lit.toNat)
          (watchSize wv_p high_lit.toNat)).map (·.2.toNat)).Nodup := by
        rw [heq_p, List.map_append]
        refine List.nodup_append.mpr ⟨hnd_d_l, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb; rintro rfl; exact hnot_hi ha
      refine ⟨(hsub_l.map (·.2.toNat)).nodup hnd_p, fun pr hmem => ?_⟩
      have hmem_p := heq_p ▸ hsub_l.subset hmem
      rcases List.mem_append.mp hmem_p with hold | hnew
      · obtain ⟨h1, h2, h3⟩ := hall_d_l pr hold
        have hne : pr.2.toNat ≠ cref.toNat := by
          rintro heq; apply hnot_hi
          exact List.mem_map.mpr ⟨pr, hold, heq⟩
        have h34 := hdisj_or _ h2 hne
        refine ⟨by simpa [h_u, FullHdr.set_wusable, hcv_p] using h1, hrefs_u ▸ h2, fun ho hng => ?_⟩
        have hng0 : ((vs_d.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          have := (hother_sw _ h2 hne).2.1
          unfold arenaClauseGarb arenaHdr at this; rwa [← this]
        rw [h34.1, h34.2]; exact h3 ho hng0
      · simp only [List.mem_singleton] at hnew; subst hnew
        refine ⟨by
            simpa [h_u, FullHdr.set_wusable, hcv_p] using hoth_lt, hrefs_u ▸ hcref_d, fun _ _ => ?_⟩
        rcases (by omega : pos_n = 0 ∨ pos_n = 1) with rfl | rfl
        · left; exact congrArg BitVec.toNat (by simpa using har_sw_pos)
        · right; exact congrArg BitVec.toNat (by simpa using har_sw_pos)
    · obtain ⟨hsz_l, hsl_l⟩ := hother_p l hl_d hll_hi
      have heq_p : arenaWatchLargePairs ws_p (watchOff wv_p l) (watchSize wv_p l) =
          arenaWatchLargePairs vs_d.watch_stk (watchOff vs_d.watch_vec l)
            (watchSize vs_d.watch_vec l) := by
        rw [hsz_l]; exact arenaWatchLargePairs_congr_slice hsl_l
      have hsub_d : (arenaWatchLargePairs ws_u (watchOff wv_u l) (watchSize wv_u l)).Sublist
          (arenaWatchLargePairs vs_d.watch_stk (watchOff vs_d.watch_vec l)
            (watchSize vs_d.watch_vec l)) :=
        heq_p ▸ hsub_l
      refine ⟨(hsub_d.map (·.2.toNat)).nodup hnd_d_l, fun pr hmem => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hall_d_l pr (hsub_d.subset hmem)
      refine ⟨by simpa [h_u, FullHdr.set_wusable, hcv_p] using h1, hrefs_u ▸ h2, fun ho hng => ?_⟩
      by_cases hrc : pr.2.toNat = cref.toNat
      · by_cases hll_pos : l = lit_pos.toNat
        · subst hll_pos; exact absurd (BitVec.eq_of_toNat_eq (by simpa using hrc)) (hnot_u pr hmem)
        · have hng0 : ((vs_d.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
            rw [hrc]; exact hng_d
          have h34 := h3 ho hng0
          have hpos_ne : (vs_d.arena[cref.toNat + 3 + pos_n]?.getD 0#32).toNat ≠ l := by
            rw [← hlit_pos]; exact Ne.symm hll_pos
          rcases (by omega : pos_n = 0 ∨ pos_n = 1) with rfl | rfl
          · have hoth4 : vs_d.arena[cref.toNat + 4]?.getD 0#32 = ar_sw[cref.toNat + 4]?.getD
              0#32 := by
              have := hoth_n_keep; simp at this; rw [this]
            rw [hrc] at h34 ⊢
            rcases h34 with hbad | h4
            · exact absurd hbad (by simpa using hpos_ne)
            · right; exact congrArg BitVec.toNat hoth4 |>.symm.trans h4
          · have hoth3 : vs_d.arena[cref.toNat + 3]?.getD 0#32 = ar_sw[cref.toNat + 3]?.getD
              0#32 := by
              have := hoth_n_keep; simp at this; rw [this]
            rw [hrc] at h34 ⊢
            rcases h34 with h3' | hbad
            · left; exact congrArg BitVec.toNat hoth3 |>.symm.trans h3'
            · exact absurd hbad (by simpa using hpos_ne)
      · have h34 := hdisj_or _ h2 hrc
        have hng0 : ((vs_d.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          have := (hother_sw _ h2 hrc).2.1
          unfold arenaClauseGarb arenaHdr at this; rwa [← this]
        rw [h34.1, h34.2]; exact h3 ho hng0
  refine ⟨⟨hsl_u.bounds, hsl_u.pos_off, hsl_u.disjoint, hsl_u.no_sentinel, hsl_u.slices,
      fun r hr => hsrch_sw r (by simpa [arenaClauseRefs, h_u, FullHdr.set_wusable] using hr),
      fun l hl => by
        have hoom_eq : h_u.oom = h_d.oom := hoom_p
        simpa [hoom_eq] using h_gen h_d.oom hdm_d hw_d.large_pairs_ok l hl⟩,
    fun hdm_u l hl =>
      h_gen 0#64 (hdm_p ▸ hdm_u) (fun l' hl' => hlp_d (hdm_p ▸ hdm_u) l' hl') l hl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
