/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision_level
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide_core
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mode_state_init
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_lcg_next
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Limits.Contracts
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Local & Framed Callee Contracts for `Proofs.Decide` (`Proofs.Decide.Deps`)

Provides the small-footprint (`7`-array) contract `assignSpec` for `kissat_assign`
plus framed `*SpecWith` contracts and `*_of_small` specializations via `ArrContractLemmas` +
`Limits.Contracts` (`0` `FrameCalc`, `0` 41-way `cases`, `0` `Src.*` / `Proof.*`, `0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide

/-- Exact `7`-array footprint of `kissat_assign(h, lit, rsn)` (`Backtrack` Tier-2). -/
@[expose] public def assignArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases]

public theorem assignArrays_nodup : assignArrays.Nodup := by decide

public theorem assignArrays_sub_decide : assignArrays ⊆ decideArrs := by decide

/-- Capacity and array-length bounds for `kissat_assign` at positive decision level. -/
public structure AssignOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  cur_level_pos : 0 < h.cur_level.toNat
  cur_level_le : h.cur_level.toNat ≤ h.max_vars.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  phases_len : vs.phases.length = h.max_vars.toNat

/-- Small-footprint (`7`-array) contract for `kissat_assign(h, lit, rsn)` at positive decision
level (`0 < h.cur_level ≤ h.max_vars`) for an unassigned variable `< h.cur_vars`. -/
@[expose] public def assignSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AssignOk h vs ∧
      lit.toNat / 2 < h.cur_vars.toNat ∧
      h.trail_end.toNat < h.max_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      (Eq (h.At hp) ⋆ ArrSet h assignArrays vs ⋆ R) m ∧
      ∀ (flags' : List (BitVec 32)) (unass' : BitVec 64)
        (phases' : List (BitVec 8)) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' := (h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass'
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags'
            level := vs.level.set v (BitVec.ofNat 32 h.cur_level.toNat)
            reason := vs.reason.set v rsn
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases' }
        (Eq (h'.At hp) ⋆ ArrSet h' assignArrays vs' ⋆ R) m' →
        Q () m'

public theorem assignSpec_xfree : Spec.XFree assignSpec := by xfree

/-! ## Framed Contracts for Legacy Shim Composition (`Decide`) -/

/-- Agreement between two `FullHdr` values on all `52` config/pointer words and core scalars
(allowing scratch scalars to vary across abstract legacy callees). -/
public structure CoreHdrEq (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  cur_vars : h'.cur_vars = h.cur_vars
  arena_len : h'.arena_len = h.arena_len
  wlen : h'.wlen = h.wlen
  dense_mode : h'.dense_mode = h.dense_mode
  trail_end : h'.trail_end = h.trail_end
  propagated : h'.propagated = h.propagated
  cur_level : h'.cur_level = h.cur_level
  unassigned : h'.unassigned = h.unassigned
  inconsistent : h'.inconsistent = h.inconsistent
  unflushed : h'.unflushed = h.unflushed

public theorem CoreHdrEq.refl (h : FullHdr) : CoreHdrEq h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreHdrEq.trans {h₁ h₂ h₃ : FullHdr}
    (a : CoreHdrEq h₁ h₂) (b : CoreHdrEq h₂ h₃) : CoreHdrEq h₁ h₃ :=
  ⟨FullHdr.CfgEq.trans a.cfg b.cfg,
   b.d_cur.trans a.d_cur, b.d_val.trans a.d_val, b.cur_vars.trans a.cur_vars,
   b.arena_len.trans a.arena_len, b.wlen.trans a.wlen, b.dense_mode.trans a.dense_mode,
   b.trail_end.trans a.trail_end, b.propagated.trans a.propagated,
   b.cur_level.trans a.cur_level, b.unassigned.trans a.unassigned,
   b.inconsistent.trans a.inconsistent, b.unflushed.trans a.unflushed⟩

public theorem CoreHdrEq.set_rng (h : FullHdr) (rng : BitVec 64) :
    CoreHdrEq h (h.set_rng_state rng) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreHdrEq.nextDecVar (h : FullHdr) (hl qsi qss : BitVec 64) :
    CoreHdrEq h (nextDecVarHdr h hl qsi qss) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Agreement on all `11` core `ArrVals` arrays preserved across `Decide` callees. -/
public structure CoreArrsEq (vs vs' : ArrVals) : Prop where
  values : vs'.values = vs.values
  flags : vs'.flags = vs.flags
  level : vs'.level = vs.level
  reason : vs'.reason = vs.reason
  trail : vs'.trail = vs.trail
  trail_pos : vs'.trail_pos = vs.trail_pos
  frame_trail : vs'.frame_trail = vs.frame_trail
  frame_dec : vs'.frame_dec = vs.frame_dec
  arena : vs'.arena = vs.arena
  watch_vec : vs'.watch_vec = vs.watch_vec
  watch_stk : vs'.watch_stk = vs.watch_stk

public theorem CoreArrsEq.refl (vs : ArrVals) : CoreArrsEq vs vs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreArrsEq.trans {v₁ v₂ v₃ : ArrVals}
    (a : CoreArrsEq v₁ v₂) (b : CoreArrsEq v₂ v₃) : CoreArrsEq v₁ v₃ :=
  ⟨b.values.trans a.values, b.flags.trans a.flags, b.level.trans a.level, b.reason.trans a.reason,
   b.trail.trans a.trail, b.trail_pos.trans a.trail_pos, b.frame_trail.trans a.frame_trail,
   b.frame_dec.trans a.frame_dec, b.arena.trans a.arena, b.watch_vec.trans a.watch_vec,
   b.watch_stk.trans a.watch_stk⟩

public theorem CoreArrsEq.with_gu (vs : ArrVals) (gu : List (BitVec 32)) :
    CoreArrsEq vs { vs with glue_used := gu } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreArrsEq.with_heap_pos (vs : ArrVals) (hp ps : List (BitVec 32)) :
    CoreArrsEq vs { vs with heap := hp, pos := ps } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Flexible `Decide` postcondition shared between canonical `DecidePost` and legacy `Shim`. -/
public structure DecidePostFlex (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  bounds : DenseHdrBounds h'
  lens_ok : ArrLensOk h' decideArrs vs'
  witness : CoreWitnessInv F0 F_cur h' vs'
  frame_dec_ok : DecideFrameDecOk h' vs'.frame_dec
  ret_cases : r = 0#64 ∨ r = 1#64
  on_0 : r = 0#64 →
    h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    h'.wlen = h.wlen ∧ h'.dense_mode = h.dense_mode ∧ h'.propagated = h.propagated ∧
    h'.inconsistent = h.inconsistent ∧
    h'.cur_level = h.cur_level ∧ h'.trail_end = h.trail_end
  on_1 : r = 1#64 →
    h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    h'.wlen = h.wlen ∧ h'.dense_mode = h.dense_mode ∧ h'.propagated = h.propagated ∧
    h'.inconsistent = h.inconsistent ∧
    h'.cur_level.toNat = h.cur_level.toNat + 1 ∧ h'.trail_end.toNat = h.trail_end.toNat + 1

/-- Small-footprint scratch/header postcondition used when deriving `decideCoreSpec`. -/
@[expose] public def DecideSmallOut (h : FullHdr) (vs : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) : Prop :=
  h' = decideHdr h h'.trail_end h'.cur_level h'.unassigned h'.rng_state
    h'.heap_len h'.q_search_idx h'.q_search_stamp ∧
  (∀ a, a ∉ decideArrs → vs' a = vs a) ∧
  (vs'.phases_target = vs.phases_target ∧ vs'.score = vs.score ∧
    vs'.q_prev = vs.q_prev ∧ vs'.q_stamp = vs.q_stamp) ∧
  GuPrefixPres vs.glue_used vs'.glue_used

@[expose] public def rdModeSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (gu' : List (BitVec 32)) (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' →
        GuPrefixPres vs.glue_used gu' → ModeStateInitOk gu' →
        HInv hp h' { vs with glue_used := gu' } F' →
        (Eq (h'.At hp) ⋆ ArrSet h' randecArrs { vs with glue_used := gu' } ⋆ F' ⋆ R) m' →
        Q () m'

@[expose] public def rdGet64SpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, idx, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ F ⋆ R) m ∧
      Q (if idx.toNat < 63 then extGet64Val vs.glue_used idx.toNat else 0#64, ()) m

@[expose] public def rdSet64SpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64, i64] [] :=
  fun (hp, idx, val, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ F ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val
          else vs.glue_used
        HInv hp h { vs with glue_used := gu' } F →
        (Eq (h.At hp) ⋆ ArrSet h randecArrs { vs with glue_used := gu' } ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def rdLcgSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ F ⋆ R) m ∧
      ∀ m',
        let rng' := lcgNextVal h.rng_state
        HInv hp (h.set_rng_state rng') vs F →
        (Eq ((h.set_rng_state rng').At hp) ⋆
          ArrSet (h.set_rng_state rng') randecArrs vs ⋆ F ⋆ R) m' →
        Q (rng' >>> 32, ()) m'

@[expose] public def randecVarLvlSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _max_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (gu' : List (BitVec 32)) (r : BitVec 64)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' →
        gu'.length = 64 → GuPrefixPres vs.glue_used gu' →
        RandecVarOk h vs.flags vs.values r →
        let vs' := { vs with glue_used := gu' }
        HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' randecArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def randecVarSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (gu' : List (BitVec 32)) (r : BitVec 64)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' →
        gu'.length = 64 → GuPrefixPres vs.glue_used gu' →
        RandecVarOk h vs.flags vs.values r →
        let vs' := { vs with glue_used := gu' }
        HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' randecArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def dcRandSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ ArrLensOk h decideArrs vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (r : BitVec 64)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' → ArrLensOk h' decideArrs vs' →
        CoreArrsEq vs vs' → PVs vs vs' → GuPrefixPres vs.glue_used vs'.glue_used →
        RandecVarOk h vs.flags vs.values r → HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def dcNextSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      NextDecVarOk h vs ∧ ArrLensOk h decideArrs vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (r : BitVec 64)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' → ArrLensOk h' decideArrs vs' →
        CoreArrsEq vs vs' → PVs vs vs' →
        (r = 0xFFFFFFFFFFFFFFFF#64 ∨
          (r.toNat < h.cur_vars.toNat ∧ vs.values[2 * r.toNat]?.getD 0#8 = 0#8)) →
        HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def dcAssignSpecWith
    (HAssignPre HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) :
    Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      AssignOk h vs ∧
      lit.toNat / 2 < h.cur_vars.toNat ∧
      h.trail_end.toNat < h.max_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      HAssignPre hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (flags' : List (BitVec 32)) (unass' : BitVec 64)
        (phases' : List (BitVec 8)) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' := (h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass'
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags'
            level := vs.level.set v (BitVec.ofNat 32 h.cur_level.toNat)
            reason := vs.reason.set v rsn
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases' }
        HInv hp h' vs' F →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def decideCoreSpecWith
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (F R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h decideArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DecideFrameDecOk h vs.frame_dec ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (F' : Mem 64 → Prop) (m' : Mem 64),
        DecidePostFlex F0 F_cur h h' vs vs' r → POut h vs h' vs' → HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def dcDrInitSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → Config.M6ExtInitOk ext' →
        (Config.M6ExtInitOk ext → M6ExtW2aPres ext ext') →
        HInv hp h vs F →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def decideSpecWith
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h decideArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DecideFrameDecOk h vs.frame_dec ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h decideArrs vs ⋆ F ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        M6Geom hp ext' → DecidePostFlex F0 F_cur h h' vs vs' r → POut h vs h' vs' →
        (r = 0#64 → ext' = ext) →
        (r = 1#64 → Config.M6ExtInitOk ext' ∧
          (Config.M6ExtInitOk ext → M6ExtW2aPres ext ext')) →
        HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' decideArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

/-! ### Small-Footprint Specializations (`HInv := fun _ _ _ F => F = emp`) -/

private theorem guArrs_sub_randec : Proofs.Limits.guArrs ⊆ randecArrs := by decide

public theorem rdMode_of_small {Γ : Env}
    (hMode : Γ.Has "kissat_mode_state_init" modeStateInitSpec) :
    Γ.Has "kissat_mode_state_init"
      (rdModeSpecWith (fun h h' => h' = h) (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  refine hMode (hp, ()) m Q X <| ArrContract.widen_bare
    (Proofs.Limits.modeStateInitC_widen guArrs_sub_randec randecArrs_nodup frameCfgStable_emp)
    () h vs R hok.glue_used_len
    (by dsimp only [Proofs.Limits.modeStateInitC]; simpa only [sep_emp, sep_assoc] using hm)
    (fun _ hf => False.elim hf) ?_
  rintro ⟨⟩ h' vs' m' ⟨_, hh_eq, hpre, hok'⟩ hm'
  subst h'
  dsimp only [Proofs.Limits.modeStateInitC] at hm'
  rw [show ArrVals.patch Proofs.Limits.guArrs vs vs' =
      { vs with glue_used := vs'.glue_used } from rfl]
    at hm'
  exact hQ h vs'.glue_used emp m' (CoreHdrEq.refl h) rfl hpre hok' rfl
    (by simpa only [sep_emp, sep_assoc] using hm')

public theorem rdGet64_of_small {Γ : Env}
    (hGet : Γ.Has "kissat_ext_get64" extGet64Spec) :
    Γ.Has "kissat_ext_get64" (rdGet64SpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  refine hGet (hp, idx, ()) m Q X <| ArrContract.widen_bare
    (Proofs.Limits.extGet64C_widen guArrs_sub_randec randecArrs_nodup frameCfgStable_emp)
    () h vs R hok.glue_used_len
    (by dsimp only [Proofs.Limits.extGet64C]; simpa only [sep_emp, sep_assoc] using hm)
    (fun ⟨r, ⟨⟩⟩ hr => by dsimp only [Proofs.Limits.extGet64C] at hr; rw [hr]; exact hQ)
    (fun _ _ _ _ ⟨_, hf⟩ _ => False.elim hf)

public theorem rdSet64_of_small {Γ : Env}
    (hSet : Γ.Has "kissat_ext_set64" extSet64Spec) :
    Γ.Has "kissat_ext_set64" (rdSet64SpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  refine hSet (hp, idx, val, ()) m Q X <| ArrContract.widen_bare
    (Proofs.Limits.extSet64C_widen guArrs_sub_randec randecArrs_nodup frameCfgStable_emp)
    () h vs R hok.glue_used_len
    (by dsimp only [Proofs.Limits.extSet64C]; simpa only [sep_emp, sep_assoc] using hm)
    (fun _ hf => False.elim hf) ?_
  rintro ⟨⟩ _ vs' m' ⟨_, rfl, hgu'⟩ hm'
  dsimp only [Proofs.Limits.extSet64C] at hm'
  rw [show ArrVals.patch Proofs.Limits.guArrs vs vs' =
        { vs with glue_used := vs'.glue_used } from rfl,
    hgu'] at hm'
  exact hQ m' rfl (by simpa only [sep_emp, sep_assoc] using hm')

public theorem rdLcg_of_small {Γ : Env}
    (hLcg : Γ.Has "kissat_lcg_next" lcgNextSpec) :
    Γ.Has "kissat_lcg_next" (rdLcgSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, rfl, hm, hQ⟩
  refine hLcg (hp, ()) m Q X ⟨h, ArrSet h randecArrs vs ⋆ emp ⋆ R, sep_cast hm (by fperm),
    fun m' hm' => hQ m' rfl (by
      have hcfg : ∀ r, h.CfgEq (h.set_rng_state r) := fun _ => rfl
      rw [← ArrSet.congr_hdr (hcfg _)]
      fperm hm')⟩

public theorem randecVarLvl_of_small {Γ : Env}
    (hLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec) :
    Γ.Has "kissat_next_random_decision_level"
      (randecVarLvlSpecWith (fun h h' => ∃ rng', h' = h.set_rng_state rng')
        (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ml, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  exact hLvl (hp, ml, ()) m Q X ⟨h, vs, emp ⋆ R, hok, sep_cast hm (by fperm),
    fun rng' gu' r m' hl hpre hrv hm' =>
      hQ (h.set_rng_state rng') gu' r emp m' (CoreHdrEq.set_rng h rng') ⟨rng', rfl⟩
        hl hpre hrv rfl (sep_cast hm' (by fperm))⟩

public theorem dcRand_of_small {Γ : Env}
    (hRand : Γ.Has "kissat_next_random_decision" randecVarSpec) :
    Γ.Has "kissat_next_random_decision"
      (dcRandSpecWith (fun h h' => ∃ rng', h' = h.set_rng_state rng')
        (fun vs vs' => ∃ gu', vs' = { vs with glue_used := gu' })
        (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hlen, rfl, hm, hQ⟩
  have hm1 := ArrSet.carve_mem randecArrs_sub_decide decideArrs_nodup randecArrs_nodup hp h vs
    (by simpa only [sep_emp, sep_assoc] using hm : (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ R) m)
  refine hRand (hp, ()) m Q X ⟨h, vs, ArrSet h (decideArrs.filter (· ∉ randecArrs)) vs ⋆ R,
    hok, hm1, fun rng' gu' r m' hgl hpre hr hm' => ?_⟩
  let h' := h.set_rng_state rng'
  let vs' := vs.set .glue_used gu'
  have hlen' : ArrLensOk h' decideArrs vs' :=
    ArrLensOk.set_eq (ArrLensOk.congr_hdr (rfl : h.CfgEq h') hlen)
      (hgl.trans (hlen .glue_used (by decide)).symm)
  have hm_out := ArrSet.merge_eq_mem randecArrs_sub_decide decideArrs_nodup randecArrs_nodup hp
    (rfl : h.CfgEq h')
    (fun _ hn => ArrVals.get_set_of_not_mem (a := .glue_used) (by decide) hn)
    (by exact hm' : (Eq (h'.At hp) ⋆ ArrSet h' randecArrs vs' ⋆
      (ArrSet h (decideArrs.filter (· ∉ randecArrs)) vs ⋆ R)) m')
  exact hQ h' vs' r emp m' (CoreHdrEq.set_rng h rng') ⟨rng', rfl⟩ hlen'
    (CoreArrsEq.with_gu vs gu') ⟨gu', rfl⟩ hpre hr rfl
    (by simpa only [sep_emp, sep_assoc] using hm_out)

public theorem dcNext_of_small {Γ : Env}
    (hNext : Γ.Has "kissat_next_decision_variable" nextDecVarSpec) :
    Γ.Has "kissat_next_decision_variable"
      (dcNextSpecWith (fun h h' => ∃ hl' qsi' qss', h' = nextDecVarHdr h hl' qsi' qss')
        (fun vs vs' => ∃ hp' ps', vs' = { vs with heap := hp', pos := ps' } ∧
          hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length)
        (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hlen, rfl, hm, hQ⟩
  have hm1 := ArrSet.carve_mem nextDecVarArrs_sub_decide decideArrs_nodup nextDecVarArrs_nodup
    hp h vs (by simpa only [sep_emp, sep_assoc] using hm :
      (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ R) m)
  refine hNext (hp, ()) m Q X ⟨h, vs, ArrSet h (decideArrs.filter (· ∉ nextDecVarArrs)) vs ⋆ R,
    hok, hm1, fun hl' qsi' qss' hp' ps' r m' hhp hps hr hm' => ?_⟩
  let h' := nextDecVarHdr h hl' qsi' qss'
  let vs' := (vs.set .heap hp').set .pos ps'
  have hlen' : ArrLensOk h' decideArrs vs' :=
    ArrLensOk.set_eq (ArrLensOk.set_eq (ArrLensOk.congr_hdr (rfl : h.CfgEq h') hlen) hhp) hps
  have hm_out := ArrSet.merge_eq_mem nextDecVarArrs_sub_decide decideArrs_nodup nextDecVarArrs_nodup
    hp (rfl : h.CfgEq h')
    (fun _ hn =>
      (ArrVals.get_set_of_not_mem (a := .pos) (by decide) hn).trans <|
        ArrVals.get_set_of_not_mem (a := .heap) (by decide) hn)
    (by exact hm' : (Eq (h'.At hp) ⋆ ArrSet h' nextDecVarArrs vs' ⋆
      (ArrSet h (decideArrs.filter (· ∉ nextDecVarArrs)) vs ⋆ R)) m')
  exact hQ h' vs' r emp m' (CoreHdrEq.nextDecVar h hl' qsi' qss') ⟨hl', qsi', qss', rfl⟩ hlen'
    (CoreArrsEq.with_heap_pos vs hp' ps') ⟨hp', ps', rfl, hhp, hps⟩ hr rfl
    (by simpa only [sep_emp, sep_assoc] using hm_out)

public theorem dcAssign_of_small {Γ : Env}
    (hAssign : Γ.Has "kissat_assign" assignSpec) :
    Γ.Has "kissat_assign"
      (dcAssignSpecWith (fun _ _ _ F => F = emp) (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hlv, hte, hv0, rfl, hm, hQ⟩
  have hm1 := ArrSet.carve_mem assignArrays_sub_decide decideArrs_nodup assignArrays_nodup hp h vs
    (by simpa only [sep_emp, sep_assoc] using hm : (Eq (h.At hp) ⋆ ArrSet h decideArrs vs ⋆ R) m)
  refine hAssign (hp, lit, rsn, ()) m Q X ⟨h, vs,
    ArrSet h (decideArrs.filter (· ∉ assignArrays)) vs ⋆ R,
    hok, hlv, hte, hv0, hm1, fun flags' unass' phases' m' hfl hph hm' => ?_⟩
  let h' := (h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass'
  let vs' : ArrVals :=
    ((((((vs.set .values ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)).set
      .flags flags').set
      .level (vs.level.set (lit.toNat / 2) (BitVec.ofNat 32 h.cur_level.toNat))).set
      .reason (vs.reason.set (lit.toNat / 2) rsn)).set
      .trail (vs.trail.set h.trail_end.toNat lit)).set
      .trail_pos (vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat))).set
      .phases phases'
  have hm_out := ArrSet.merge_eq_mem assignArrays_sub_decide decideArrs_nodup assignArrays_nodup hp
    (rfl : h.CfgEq h')
    (fun _ hn =>
      (ArrVals.get_set_of_not_mem (a := .phases) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .trail_pos) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .trail) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .reason) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .level) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .flags) (by decide) hn).trans <|
        ArrVals.get_set_of_not_mem (a := .values) (by decide) hn)
    (by exact hm' : (Eq (h'.At hp) ⋆ ArrSet h' assignArrays vs' ⋆
      (ArrSet h (decideArrs.filter (· ∉ assignArrays)) vs ⋆ R)) m')
  exact hQ flags' unass' phases' m' hfl hph rfl
    (by simpa only [arrset_simp, sep_emp, sep_assoc] using hm_out)

public theorem decideCore_of_small {Γ : Env}
    (hCore : Γ.Has "kissat_decide_core" decideCoreSpec) :
    Γ.Has "kissat_decide_core"
      (decideCoreSpecWith DecideSmallOut (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, F, R, hb, hlen, hw, hfd, rfl, hm, hQ⟩
  exact hCore (hp, ()) m Q X ⟨F0, F_cur, h, vs, emp ⋆ R, hb, hlen, hw, hfd, sep_cast hm (by fperm),
    fun r h' vs' m' hpst hm' => hQ r h' vs' emp m'
      ⟨hpst.bounds, hpst.lens_ok, hpst.witness, hpst.frame_dec_ok, hpst.ret_cases,
        fun h0 => by
          obtain ⟨hcl, hte⟩ := hpst.on_0 h0
          have hc : h.CfgEq h' := by rw [hpst.hdr_eq]; rfl
          refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, hcl, hte⟩ <;> rw [hpst.hdr_eq] <;> rfl,
        fun h1 => by
          obtain ⟨hcl, hte⟩ := hpst.on_1 h1
          have hc : h.CfgEq h' := by rw [hpst.hdr_eq]; rfl
          refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, hcl, hte⟩ <;> rw [hpst.hdr_eq] <;> rfl⟩
      ⟨hpst.hdr_eq, hpst.unowned_eq, hpst.read_only_eq, hpst.gu_pres⟩ rfl
      (sep_cast hm' (by fperm))⟩

public theorem dcDrInit_of_small {Γ : Env}
    (hDr : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec) :
    Γ.Has "kissat_decision_rate_init" (dcDrInitSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hg, rfl, hm, hQ⟩
  exact hDr (hp, ()) m Q X ⟨h, ext, ArrSet h decideArrs vs ⋆ emp ⋆ R, hg, sep_cast hm (by fperm),
    fun ext' m' hg' hi' hpres' hm' => hQ ext' m' hg' hi' hpres' rfl (sep_cast hm' (by fperm))⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
