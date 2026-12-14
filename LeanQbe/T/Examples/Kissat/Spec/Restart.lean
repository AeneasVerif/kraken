/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Restart` (`Spec.Restart`)

Coalesced specification module defining `Restart` contracts and `specs` matching
`Src.Restart.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-! ## 1. Transitive `ArrSet` Footprints -/

/-- Exact `16`-array transitive footprint of `kissat_restart(h)` (`backtrackArrays` +
`.frame_dec`, `.q_prev`, `.glue_used`). -/
@[expose] def restartArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .frame_dec,
   .phases_target, .phases_best, .heap, .pos, .score, .q_prev, .q_stamp, .glue_used]

/-- Exact `6`-array transitive solver-array footprint of `kissat_switch_search_mode(h)`
(paired with `M6HdrExt`). -/
@[expose] def switchModeArrs : List ArrayFieldTag :=
  [.flags, .heap, .pos, .score, .q_stamp, .glue_used]

/-! ## 2. `kissat_restarting` Header Transition -/

/-- Exact `FullHdr` update of `kissat_restarting(h)`: modifies only `rel_trigger` and
`restart_limit`. -/
@[expose] noncomputable def restartingHdr (h : FullHdr) (rt' rl' : BitVec 64) : FullHdr :=
  (h.set_rel_trigger rt').set_restart_limit rl'

/-! ## 3. `kissat_restart` Header Transition & Postcondition -/

/-- Exact `FullHdr` transition of `kissat_restart(h)`: modifies only `restarts`, `rng_state`,
`heap_len`, `q_search_idx`, `q_search_stamp`, `trail_end`, `propagated`, `cur_level`, `unassigned`,
`target_assigned`, and `best_assigned`. -/
@[expose] noncomputable def restartHdr (h : FullHdr)
    (rst' rng' hl' qsi' qss' te' prop' cl' unass' ta' ba' : BitVec 64) : FullHdr :=
  ((((((((((h.set_restarts rst').set_rng_state rng').set_heap_len hl').set_q_search_idx
    qsi').set_q_search_stamp qss').set_trail_end te').set_propagated prop').set_cur_level
      cl').set_unassigned unass').set_target_assigned ta').set_best_assigned ba'

/-- Postcondition package for `kissat_restart(h)`. -/
structure RestartPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  hdr_eq : h' = restartHdr h h'.restarts h'.rng_state h'.heap_len h'.q_search_idx
    h'.q_search_stamp h'.trail_end h'.propagated h'.cur_level h'.unassigned
    h'.target_assigned h'.best_assigned
  bounds : DenseHdrBounds h'
  lens_ok : ArrLensOk h' restartArrs vs'
  unowned_eq : ∀ a, a ∉ restartArrs → vs' a = vs a
  read_only_eq : vs'.flags = vs.flags ∧ vs'.frame_trail = vs.frame_trail ∧
    vs'.frame_dec = vs.frame_dec ∧ vs'.score = vs.score ∧
    vs'.q_prev = vs.q_prev ∧ vs'.q_stamp = vs.q_stamp
  gu_pres : GuPrefixPres vs.glue_used vs'.glue_used
  witness : CoreWitnessInv F0 F_cur h' vs'
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat

/-! ## 4. `kissat_switch_search_mode` Preconditions, Header Transition & Postcondition -/

/-- Capacity and array-length preconditions for `kissat_switch_search_mode(h)`. -/
structure SwitchModeOk (h : FullHdr) (vs : ArrVals) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 32
  flags_le : h.cur_vars.toNat ≤ vs.flags.length
  heap_le : h.cur_vars.toNat ≤ vs.heap.length
  pos_le : h.cur_vars.toNat ≤ vs.pos.length
  score_le : h.cur_vars.toNat ≤ vs.score.length
  q_stamp_le : h.cur_vars.toNat ≤ vs.q_stamp.length
  glue_used_len : vs.glue_used.length = 64

/-- Exact `FullHdr` transition of `kissat_switch_search_mode(h)`: modifies only non-core
mode/schedule/tier/EMA/heap/queue scratch scalars (`20` fields). -/
@[expose] noncomputable def switchModeHdr (h : FullHdr)
    (st mtl mcl mst rw ru rv rt hl qsi qss sw mc rl fb fe sb se t1 t2 : BitVec 64) : FullHdr :=
  (((((((((((((((((((h.set_stable st).set_mode_tick_lim mtl).set_mode_confl_lim
    mcl).set_mode_saved_ticks mst).set_rel_wait rw).set_rel_u ru).set_rel_v
      rv).set_rel_trigger rt).set_heap_len hl).set_q_search_idx qsi).set_q_search_stamp
        qss).set_switched sw).set_mode_count mc).set_restart_limit rl).set_ema_fast_biased
          fb).set_ema_fast_exp fe).set_ema_slow_biased sb).set_ema_slow_exp se).set_tier1
            t1).set_tier2 t2

/-- Postcondition package for `kissat_switch_search_mode(h)`. -/
structure SwitchModePost (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) : Prop where
  m6 : M6Geom hp ext'
  hdr_eq : h' = switchModeHdr h h'.stable h'.mode_tick_lim h'.mode_confl_lim h'.mode_saved_ticks
    h'.rel_wait h'.rel_u h'.rel_v h'.rel_trigger h'.heap_len h'.q_search_idx h'.q_search_stamp
    h'.switched h'.mode_count h'.restart_limit h'.ema_fast_biased h'.ema_fast_exp
    h'.ema_slow_biased h'.ema_slow_exp h'.tier1 h'.tier2
  gu_pres : GuPrefixPres vs.glue_used vs'.glue_used
  gu_len : vs'.glue_used.length = 64
  heap_len_eq : vs'.heap.length = vs.heap.length
  pos_len_eq : vs'.pos.length = vs.pos.length
  ro_eq : vs'.flags = vs.flags ∧ vs'.score = vs.score ∧ vs'.q_stamp = vs.q_stamp
  unowned_eq : ∀ a, a ∉ switchModeArrs → vs' a = vs a

/-- Small-footprint contract for `kissat_switch_search_mode(h)`: owns `FullHdr`, `M6HdrExt`, and
the `6` arrays `switchModeArrs`, toggling focused/stable search mode and updating `M6HdrExt` and
heap/queue/average state (`SwitchModePost`). -/
@[expose] def switchModeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SwitchModeOk h vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        SwitchModePost hp h h' ext' vs vs' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_restarting(h)`: owns only `FullHdr`, updates at most
`rel_trigger` and `restart_limit` (unchanged when returning `0#64`), and returns `0#64` or
`1#64`. -/
@[expose] def restartingSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ (rt' rl' r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 → rt' = h.rel_trigger ∧ rl' = h.restart_limit) →
        let h' := restartingHdr h rt' rl'
        (Eq (h'.At hp) ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_restart(h)`: owns `FullHdr` and the `16` arrays in
`restartArrs`, picks a reuse prefix via `kissat_next_random_decision_level` /
`kissat_next_decision_variable` and backtracks via `kissat_backtrack`, preserving
`CoreWitnessInv` and ensuring `h'.cur_level.toNat ≤ h.cur_level.toNat`. -/
@[expose] def restartSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h restartArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h restartArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        RestartPost F0 F_cur h h' vs vs' →
        (Eq (h'.At hp) ⋆ ArrSet h' restartArrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical `3`-row `SpecEntry` table matching `Src.Restart.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_restarting",         [i64], [i64], restartingSpec, true⟩
  , ⟨"kissat_restart",            [i64], [],    restartSpec,    true⟩
  , ⟨"kissat_switch_search_mode", [i64], [],    switchModeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Restart
