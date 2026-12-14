/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Decide` (`Spec.Decide`)

Coalesced specification module defining `Decide` contracts and `specs` matching
`Src.Decide.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Decide

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-! ## 1. Transitive `ArrSet` Footprints -/

/-- Exact `7`-array transitive footprint of `kissat_next_decision_variable(h)`. -/
@[expose] def nextDecVarArrs : List ArrayFieldTag :=
  [.values, .flags, .heap, .pos, .score, .q_prev, .q_stamp]

/-- Exact `3`-array transitive footprint of `kissat_next_random_decision_level` and
`kissat_next_random_decision`. -/
@[expose] def randecArrs : List ArrayFieldTag :=
  [.values, .flags, .glue_used]

/-- Exact `16`-array transitive footprint of `kissat_decide_core` and `kissat_decide`. -/
@[expose] def decideArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .frame_dec,
   .phases, .phases_target, .heap, .pos, .score, .q_prev, .q_stamp, .glue_used]

/-! ## 2. `kissat_next_decision_variable` Bounds & Header Transition -/

/-- Capacity and array-length preconditions for `kissat_next_decision_variable(h)`. -/
structure NextDecVarOk (h : FullHdr) (vs : ArrVals) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 32
  values_le : 2 * h.cur_vars.toNat ≤ vs.values.length
  flags_le : h.cur_vars.toNat ≤ vs.flags.length
  heap_le : h.cur_vars.toNat ≤ vs.heap.length
  pos_le : h.cur_vars.toNat ≤ vs.pos.length
  score_le : h.cur_vars.toNat ≤ vs.score.length
  q_prev_le : h.cur_vars.toNat ≤ vs.q_prev.length
  q_stamp_le : h.cur_vars.toNat ≤ vs.q_stamp.length

/-- Exact `FullHdr` update of `kissat_next_decision_variable(h)`: modifies only
`heap_len`, `q_search_idx`, and `q_search_stamp`. -/
@[expose] noncomputable def nextDecVarHdr (h : FullHdr) (hl' qsi' qss' : BitVec 64) : FullHdr :=
  ((h.set_heap_len hl').set_q_search_idx qsi').set_q_search_stamp qss'

/-! ## 3. Random Decision Variable Selection Bounds & Postcondition -/

/-- Capacity and array-length preconditions for `kissat_next_random_decision*`. -/
structure RandecOk (h : FullHdr) (vs : ArrVals) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 32
  values_le : 2 * h.cur_vars.toNat ≤ vs.values.length
  flags_le : h.cur_vars.toNat ≤ vs.flags.length
  glue_used_len : vs.glue_used.length = 64

/-- Valid random-decision return value: sentinel `-1` or an active unassigned variable. -/
@[expose] def RandecVarOk (h : FullHdr) (fl : List (BitVec 32))
    (vals : List (BitVec 8)) (r : BitVec 64) : Prop :=
  r = 0xFFFFFFFFFFFFFFFF#64 ∨
  (r.toNat < h.cur_vars.toNat ∧
    (fl[r.toNat]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧
    vals[2 * r.toNat]?.getD 0#8 = 0#8)

/-! ## 4. Decision Assignment Bounds, Frame-Dec Invariant & Postcondition -/

/-- Decision-literal bounds for `frame_dec[1 ..= h.cur_level]`. -/
@[expose] def DecideFrameDecOk (h : FullHdr) (fd : List (BitVec 32)) : Prop :=
  ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → (fd[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

/-- Exact `FullHdr` transition of `kissat_decide_core` / `kissat_decide`: modifies only
`trail_end`, `cur_level`, `unassigned`, `rng_state`, `heap_len`, `q_search_idx`, and
`q_search_stamp`. -/
@[expose] noncomputable def decideHdr (h : FullHdr)
    (te' cl' unass' rng' hl' qsi' qss' : BitVec 64) : FullHdr :=
  ((((((h.set_trail_end te').set_cur_level cl').set_unassigned unass').set_rng_state
    rng').set_heap_len hl').set_q_search_idx qsi').set_q_search_stamp qss'

/-- Shared postcondition package for `kissat_decide_core` and `kissat_decide`. -/
structure DecidePost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  hdr_eq : h' = decideHdr h h'.trail_end h'.cur_level h'.unassigned
    h'.rng_state h'.heap_len h'.q_search_idx h'.q_search_stamp
  bounds : DenseHdrBounds h'
  lens_ok : ArrLensOk h' decideArrs vs'
  unowned_eq : ∀ a, a ∉ decideArrs → vs' a = vs a
  read_only_eq : vs'.phases_target = vs.phases_target ∧ vs'.score = vs.score ∧
    vs'.q_prev = vs.q_prev ∧ vs'.q_stamp = vs.q_stamp
  gu_pres : GuPrefixPres vs.glue_used vs'.glue_used
  witness : CoreWitnessInv F0 F_cur h' vs'
  frame_dec_ok : DecideFrameDecOk h' vs'.frame_dec
  ret_cases : r = 0#64 ∨ r = 1#64
  on_0 : r = 0#64 → h'.cur_level = h.cur_level ∧ h'.trail_end = h.trail_end
  on_1 : r = 1#64 →
    h'.cur_level.toNat = h.cur_level.toNat + 1 ∧
    h'.trail_end.toNat = h.trail_end.toNat + 1

/-- Small-footprint contract for `kissat_next_decision_variable(h)`: owns `FullHdr` and the `7`
arrays `nextDecVarArrs`, updating only `heap_len`/`q_search_idx`/`q_search_stamp` and
`heap`/`pos` (preserving lengths), and returns `-1` or an unassigned variable index
`< h.cur_vars`. -/
@[expose] def nextDecVarSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      NextDecVarOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h nextDecVarArrs vs ⋆ R) m ∧
      ∀ (hl' qsi' qss' : BitVec 64) (hp' ps' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        hp'.length = vs.heap.length → ps'.length = vs.pos.length →
        (r = 0xFFFFFFFFFFFFFFFF#64 ∨
          (r.toNat < h.cur_vars.toNat ∧ vs.values[2 * r.toNat]?.getD 0#8 = 0#8)) →
        let h' := nextDecVarHdr h hl' qsi' qss'
        let vs' := { vs with heap := hp', pos := ps' }
        (Eq (h'.At hp) ⋆ ArrSet h' nextDecVarArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_next_random_decision_level(h, max_lvl)`: owns `FullHdr`
and `randecArrs` (`values`, `flags`, `glue_used`), mutating only `h.rng_state` and
`glue_used[36..63]` (`GuPrefixPres`), returning `-1` or an active unassigned variable. -/
@[expose] def randecVarLvlSpec : Spec [i64, i64] [i64] :=
  fun (hp, _max_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      RandecOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ R) m ∧
      ∀ (rng' : BitVec 64) (gu' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        gu'.length = 64 → GuPrefixPres vs.glue_used gu' →
        RandecVarOk h vs.flags vs.values r →
        let h' := h.set_rng_state rng'
        let vs' := { vs with glue_used := gu' }
        (Eq (h'.At hp) ⋆ ArrSet h' randecArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_next_random_decision(h)`: owns `FullHdr` and `randecArrs`
(`values`, `flags`, `glue_used`), mutating only `h.rng_state` and `glue_used[36..63]`
(`GuPrefixPres`), returning `-1` or an active unassigned variable. -/
@[expose] def randecVarSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      RandecOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ R) m ∧
      ∀ (rng' : BitVec 64) (gu' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        gu'.length = 64 → GuPrefixPres vs.glue_used gu' →
        RandecVarOk h vs.flags vs.values r →
        let h' := h.set_rng_state rng'
        let vs' := { vs with glue_used := gu' }
        (Eq (h'.At hp) ⋆ ArrSet h' randecArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_decide_core(h)`: owns `FullHdr` and the `16` arrays in
`decideArrs`, preserves `CoreWitnessInv` and `DecideFrameDecOk`, and either returns `0#64`
(no unassigned active variable) or makes one branching decision (`1#64`, advancing `cur_level` and
`trail_end` by `1`). -/
@[expose] def decideCoreSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h decideArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DecideFrameDecOk h vs.frame_dec ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DecidePost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_decide(h)`: owns `FullHdr`, `M6HdrExt`, and the `16`
arrays in `decideArrs`; wraps `kissat_decide_core` and initializes/increments decision-rate state in
`M6HdrExt` on `r = 1#64` while preserving W2a tier/watermark words (`M6ExtW2aPres`). -/
@[expose] def decideSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h decideArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DecideFrameDecOk h vs.frame_dec ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h decideArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → DecidePost F0 F_cur h h' vs vs' r →
        (r = 0#64 → ext' = ext) →
        (r = 1#64 → Config.M6ExtInitOk ext' ∧
          (Config.M6ExtInitOk ext → M6ExtW2aPres ext ext')) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' decideArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `5`-row `SpecEntry` table matching `Src.Decide.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_next_decision_variable",       [i64],      [i64], nextDecVarSpec,   true⟩
  , ⟨"kissat_next_random_decision_level", [i64, i64], [i64], randecVarLvlSpec, true⟩
  , ⟨"kissat_next_random_decision",       [i64],      [i64], randecVarSpec,    true⟩
  , ⟨"kissat_decide_core",                [i64],      [i64], decideCoreSpec,   true⟩
  , ⟨"kissat_decide",                     [i64],      [i64], decideSpec,       true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Decide
