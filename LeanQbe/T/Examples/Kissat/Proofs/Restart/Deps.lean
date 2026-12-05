/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision_level
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_swap_averages
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_switch_search_mode
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas

/-!
# Local & Framed Callee Contracts for `Proofs.Restart` (`Proofs.Restart.Deps`)

Defines `BacktrackOk`, `BacktrackPost`, `backtrackSpec`, `backtrackSpec_xfree`, and framed
`*SpecWith` / `*_of_small` adapters for legacy shim composition (`kissat_restart` and
`kissat_switch_search_mode`) (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Restart
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Preconditions required by `kissat_backtrack(h, target_lvl)` on `backtrackArrays`. -/
public structure BacktrackOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (target_lvl : BitVec 64) : Prop where
  bounds : DenseHdrBounds h
  lens_ok : ArrLensOk h backtrackArrays vs
  witness : CoreWitnessInv F0 F_cur h vs
  lvl_le : target_lvl.toNat ≤ h.cur_level.toNat

/-- Postcondition package ensured by `kissat_backtrack(h, target_lvl)`. -/
public structure BacktrackPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (target_lvl : BitVec 64) : Prop where
  hdr_eq : h' = backtrackHdr h h'.heap_len h'.q_search_idx h'.q_search_stamp h'.trail_end
    h'.propagated h'.cur_level h'.unassigned h'.target_assigned h'.best_assigned
  bounds : DenseHdrBounds h'
  lens_ok : ArrLensOk h' backtrackArrays vs'
  unowned_eq : ∀ a, a ∉ backtrackArrays → vs' a = vs a
  ro_eq : vs'.flags = vs.flags ∧ vs'.frame_trail = vs.frame_trail ∧
    vs'.score = vs.score ∧ vs'.q_stamp = vs.q_stamp
  witness : CoreWitnessInv F0 F_cur h' vs'
  cur_level_eq : h'.cur_level.toNat = min h.cur_level.toNat target_lvl.toNat

/-- Small-footprint `13`-array contract for `kissat_backtrack(h, target_lvl)`. -/
@[expose] public def backtrackSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BacktrackOk F0 F_cur h vs target_lvl ∧
      (Eq (h.At hp) ⋆ ArrSet h backtrackArrays vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BacktrackPost F0 F_cur h h' vs vs' target_lvl →
        (Eq (h'.At hp) ⋆ ArrSet h' backtrackArrays vs' ⋆ R) m' →
        Q () m'

public theorem backtrackSpec_xfree : Spec.XFree backtrackSpec := by xfree

/-! ## Shared Core-Header / Core-Array Preservation Predicates -/

/-- Agreement between two `FullHdr` values on all `52` config/pointer words and core scalars. -/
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

public theorem CoreHdrEq.set_restarts (h : FullHdr) (r : BitVec 64) :
    CoreHdrEq h (h.set_restarts r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreHdrEq.set_rng (h : FullHdr) (r : BitVec 64) :
    CoreHdrEq h (h.set_rng_state r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreHdrEq.set_heap_len (h : FullHdr) (hl : BitVec 64) :
    CoreHdrEq h (h.set_heap_len hl) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreHdrEq.nextDecVar (h : FullHdr) (hl qsi qss : BitVec 64) :
    CoreHdrEq h (nextDecVarHdr h hl qsi qss) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem CoreHdrEq.of_switchModeHdrMod {h h' : FullHdr} (hm : SwitchModeHdrMod h h') :
    CoreHdrEq h h' := by
  rcases hm with ⟨st, mtl, mcl, mst, rw, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    t1, t2, rfl⟩
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Agreement on all `11` core `ArrVals` arrays preserved across `Restart` callees. -/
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

/-! ## Framed Contracts for `kissat_restart` -/

/-- Flexible postcondition for `kissat_restart` between `RestartPost` and `Shim`. -/
public structure RestartPostFlex (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  bounds : DenseHdrBounds h'
  lens_ok : ArrLensOk h' restartArrs vs'
  witness : CoreWitnessInv F0 F_cur h' vs'
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat

/-- Small-footprint scratch/header postcondition used when deriving `restartSpec`. -/
@[expose] public def RestartSmallOut (h : FullHdr) (vs : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) : Prop :=
  h' = restartHdr h h'.restarts h'.rng_state h'.heap_len h'.q_search_idx
    h'.q_search_stamp h'.trail_end h'.propagated h'.cur_level h'.unassigned
    h'.target_assigned h'.best_assigned ∧
  (∀ a, a ∉ restartArrs → vs' a = vs a) ∧
  (vs'.flags = vs.flags ∧ vs'.frame_trail = vs.frame_trail ∧
    vs'.frame_dec = vs.frame_dec ∧ vs'.score = vs.score ∧
    vs'.q_prev = vs.q_prev ∧ vs'.q_stamp = vs.q_stamp) ∧
  GuPrefixPres vs.glue_used vs'.glue_used

@[expose] public def rsRandLvlSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _max_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      RandecOk h vs ∧ ArrLensOk h restartArrs vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h restartArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (r : BitVec 64)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' → ArrLensOk h' restartArrs vs' →
        CoreArrsEq vs vs' → PVs vs vs' → GuPrefixPres vs.glue_used vs'.glue_used →
        RandecVarOk h vs.flags vs.values r → HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' restartArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def rsNextDecSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      NextDecVarOk h vs ∧ ArrLensOk h restartArrs vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h restartArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (r : BitVec 64)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' → ArrLensOk h' restartArrs vs' →
        CoreArrsEq vs vs' → PVs vs vs' →
        (r = 0xFFFFFFFFFFFFFFFF#64 ∨
          (r.toNat < h.cur_vars.toNat ∧ vs.values[2 * r.toNat]?.getD 0#8 = 0#8)) →
        HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' restartArrs vs' ⋆ F' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def rsBackSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (F R : Mem 64 → Prop),
      BacktrackOk F0 F_cur h vs target_lvl ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h restartArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BacktrackPost F0 F_cur h h' vs vs' target_lvl → HInv hp h' vs' F →
        (Eq (h'.At hp) ⋆ ArrSet h' restartArrs vs' ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def restartSpecWith
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (F R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h restartArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
        HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h restartArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (F' : Mem 64 → Prop) (m' : Mem 64),
        RestartPostFlex F0 F_cur h h' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' restartArrs vs' ⋆ F' ⋆ R) m' →
        Q () m'

/-! ## Framed Contracts for `kissat_switch_search_mode` -/

/-- Small-footprint `ArrVals` invariant for `kissat_switch_search_mode`. -/
@[expose] public def SwitchVsEq (vs vs' : ArrVals) : Prop :=
  vs'.heap.length = vs.heap.length ∧
  vs'.pos.length = vs.pos.length ∧
  vs'.flags = vs.flags ∧
  vs'.score = vs.score ∧
  vs'.q_stamp = vs.q_stamp ∧
  vs'.glue_used.length = 64 ∧
  GuPrefixPres vs.glue_used vs'.glue_used ∧
  (∀ a, a ∉ switchModeArrs → vs' a = vs a)

public theorem SwitchVsEq.refl {vs : ArrVals} (hgl : vs.glue_used.length = 64) :
    SwitchVsEq vs vs :=
  ⟨rfl, rfl, rfl, rfl, rfl, hgl, guPres_refl _, fun _ _ => rfl⟩

public theorem SwitchVsEq.trans {v₁ v₂ v₃ : ArrVals}
    (a : SwitchVsEq v₁ v₂) (b : SwitchVsEq v₂ v₃) : SwitchVsEq v₁ v₃ :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
   b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.1, guPres_trans a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1,
   fun k hk => (b.2.2.2.2.2.2.2 k hk).trans (a.2.2.2.2.2.2.2 k hk)⟩

public theorem SwitchModeHdrMod.trans {h₁ h₂ h₃ : FullHdr}
    (a : SwitchModeHdrMod h₁ h₂) (b : SwitchModeHdrMod h₂ h₃) : SwitchModeHdrMod h₁ h₃ := by
  rcases a with ⟨s1, mt1, mc1, ms1, rw1, ru1, rv1, rt1, hl1, qsi1, qss1, sw1, m1, rl1,
    fb1, fe1, sb1, se1, t11, t12, rfl⟩
  rcases b with ⟨s2, mt2, mc2, ms2, rw2, ru2, rv2, rt2, hl2, qsi2, qss2, sw2, m2, rl2,
    fb2, fe2, sb2, se2, t21, t22, rfl⟩
  refine ⟨s2, mt2, mc2, ms2, rw2, ru2, rv2, rt2, hl2, qsi2, qss2, sw2, m2, rl2,
    fb2, fe2, sb2, se2, t21, t22, ?_⟩
  cases h₁; rfl

/-- Flexible postcondition for `kissat_switch_search_mode` shared between `SwitchModePost`
and `Shim`. -/
public structure SwitchModePostFlex (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) : Prop where
  m6 : M6Geom hp ext'
  core_eq : CoreHdrEq h h'
  flags_eq : vs'.flags = vs.flags
  gu_len : vs'.glue_used.length = 64

@[expose] public def swWm4GetSpecGen (WWm : List (BitVec 64) → BitVec 64 → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ r : BitVec 64, WWm ext r →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m →
        Q (r, ()) m

public abbrev swWm4GetSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [i64] :=
  swWm4GetSpecGen (fun ext r => r = wm4Read ext) HInv

@[expose] public def swWm4SetSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ vs.glue_used.length = 64 ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' → M6Geom hp ext' →
        (ext' = wm4Write ext v → True) →
        vs'.glue_used.length = 64 → vs'.heap.length = vs.heap.length →
        vs'.pos.length = vs.pos.length → vs'.score.length = vs.score.length →
        vs'.q_stamp.length = vs.q_stamp.length → vs'.flags = vs.flags →
        PVs vs vs' → HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ F' ⋆ R) m' →
        Q () m'

@[expose] public def swHeapStepSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      HeapOk h vs.heap vs.pos vs.score ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (hp' ps' : List (BitVec 32)) (m' : Mem 64),
        hp'.length = vs.heap.length → ps'.length = vs.pos.length →
        let vs' := { vs with heap := hp', pos := ps' }
        HInv hp h vs' F →
        (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs' ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def swPushHeapSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      HeapOk h vs.heap vs.pos vs.score ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (hl' : BitVec 64) (hp' ps' : List (BitVec 32)) (m' : Mem 64),
        hp'.length = vs.heap.length → ps'.length = vs.pos.length →
        let h' := h.set_heap_len hl'
        let vs' := { vs with heap := hp', pos := ps' }
        HInv hp h' vs' F →
        (Eq (h'.At hp) ⋆ ArrSet h' switchModeArrs vs' ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def swEmaSwapSpecGen (WSt : FullHdr → BitVec 64 → Prop)
    (PHdr : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64, i64] [] :=
  fun (hp, _old_m, new_m, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      vs.glue_used.length = 64 ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (F' : Mem 64 → Prop) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' →
        vs'.flags = vs.flags → PVs vs vs' →
        GuPrefixPres vs.glue_used vs'.glue_used → ModeStateInitOk vs'.glue_used →
        WSt h' new_m →
        HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ ArrSet h' switchModeArrs vs' ⋆ F' ⋆ R) m' →
        Q () m'

public abbrev swEmaSwapSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64, i64] [] :=
  swEmaSwapSpecGen (fun h' nm => h'.stable = if nm ≠ 0#64 then 1#64 else 0#64)
    PHdr PVs HInv

@[expose] public def swDrInitSpecGen
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → Config.M6ExtInitOk ext' →
        (Config.M6ExtInitOk ext → W2a ext ext') →
        HInv hp h vs F →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m' →
        Q () m'

public abbrev swDrInitSpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  swDrInitSpecGen M6ExtW2aPres HInv

@[expose] public def swGet64SpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, idx, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      vs.glue_used.length = 64 ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      Q (if idx.toNat < 63 then extGet64Val vs.glue_used idx.toNat else 0#64, ()) m

@[expose] public def swSet64SpecWith
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64, i64, i64] [] :=
  fun (hp, idx, val, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (F R : Mem 64 → Prop),
      vs.glue_used.length = 64 ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val
          else vs.glue_used
        HInv hp h { vs with glue_used := gu' } F →
        (Eq (h.At hp) ⋆ ArrSet h switchModeArrs { vs with glue_used := gu' } ⋆ F ⋆ R) m' →
        Q () m'

@[expose] public def switchModeSpecWith
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ SwitchModeOk h vs ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (F' : Mem 64 → Prop) (m' : Mem 64),
        SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ F' ⋆ R) m' →
        Q () m'

/-! ### Small-Footprint Specializations (`HInv := fun _ _ _ F => F = emp`) -/

private theorem cfgEq_set_hl (h : FullHdr) (hl : BitVec 64) :
    h.CfgEq (h.set_heap_len hl) := rfl

private theorem cfgEq_set_rng (h : FullHdr) (rng : BitVec 64) :
    h.CfgEq (h.set_rng_state rng) := rfl

public theorem rsRandLvl_of_small {Γ : Env}
    (hLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec) :
    Γ.Has "kissat_next_random_decision_level"
      (rsRandLvlSpecWith (fun h h' => ∃ rng', h' = h.set_rng_state rng')
        (fun vs vs' => ∃ gu', vs' = { vs with glue_used := gu' })
        (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ml, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hlen, rfl, hm, hQ⟩
  rw [ArrSet.carve randecArrs randecArrs_sub_restart restartArrs_nodup
    (by decide : randecArrs.Nodup)] at hm
  refine hLvl (hp, ml, ()) m Q X
    ⟨h, vs, ArrSet h (restartArrs.filter (· ∉ randecArrs)) vs ⋆ emp ⋆ R,
    hok, by framecalc, fun rng' gu' r m' hgl hpre hr hm' => ?_⟩
  let h' := h.set_rng_state rng'
  let vs' := { vs with glue_used := gu' }
  have hrest : ArrSet h' (restartArrs.filter (· ∉ randecArrs)) vs' =
      ArrSet h (restartArrs.filter (· ∉ randecArrs)) vs := by
    rw [ArrSet.congr_hdr rfl]; apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hlen' : ArrLensOk h' restartArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (cfgEq_set_rng h rng') a]
    cases a <;> first | exact absurd ha (by decide) | exact hgl | exact hlen _ ha
  exact hQ h' vs' r emp m' (CoreHdrEq.set_rng h rng') ⟨rng', rfl⟩ hlen'
    (CoreArrsEq.with_gu vs gu') ⟨gu', rfl⟩ hpre hr rfl (by
      rw [ArrSet.carve randecArrs randecArrs_sub_restart restartArrs_nodup
        (by decide : randecArrs.Nodup), hrest]
      framecalc)

public theorem rsNextDec_of_small {Γ : Env}
    (hNext : Γ.Has "kissat_next_decision_variable" nextDecVarSpec) :
    Γ.Has "kissat_next_decision_variable"
      (rsNextDecSpecWith (fun h h' => ∃ hl' qsi' qss', h' = nextDecVarHdr h hl' qsi' qss')
        (fun vs vs' => ∃ hp' ps', vs' = { vs with heap := hp', pos := ps' } ∧
          hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length)
        (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hlen, rfl, hm, hQ⟩
  rw [ArrSet.carve nextDecVarArrs nextDecVarArrs_sub_restart restartArrs_nodup
    (by decide : nextDecVarArrs.Nodup)] at hm
  refine hNext (hp, ()) m Q X ⟨h, vs,
    ArrSet h (restartArrs.filter (· ∉ nextDecVarArrs)) vs ⋆ emp ⋆ R,
    hok, by framecalc, fun hl' qsi' qss' hp' ps' r m' hhp hps hr hm' => ?_⟩
  let h' := nextDecVarHdr h hl' qsi' qss'
  let vs' := { vs with heap := hp', pos := ps' }
  have hrest : ArrSet h' (restartArrs.filter (· ∉ nextDecVarArrs)) vs' =
      ArrSet h (restartArrs.filter (· ∉ nextDecVarArrs)) vs := by
    rw [ArrSet.congr_hdr rfl]; apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hlen' : ArrLensOk h' restartArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (rfl : h.CfgEq h') a]
    cases a <;> first
      | exact absurd ha (by decide)
      | exact hhp.trans (hlen .heap (by decide))
      | exact hps.trans (hlen .pos (by decide))
      | exact hlen _ ha
  exact hQ h' vs' r emp m' (CoreHdrEq.nextDecVar h hl' qsi' qss') ⟨hl', qsi', qss', rfl⟩ hlen'
    (CoreArrsEq.with_heap_pos vs hp' ps') ⟨hp', ps', rfl, hhp, hps⟩ hr rfl (by
      rw [ArrSet.carve nextDecVarArrs nextDecVarArrs_sub_restart restartArrs_nodup
        (by decide : nextDecVarArrs.Nodup), hrest]
      framecalc)

public theorem rsBack_of_small {Γ : Env}
    (hBack : Γ.Has "kissat_backtrack" backtrackSpec) :
    Γ.Has "kissat_backtrack" (rsBackSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, F, R, hok, rfl, hm, hQ⟩
  rw [ArrSet.carve backtrackArrays backtrackArrays_sub_restart restartArrs_nodup
    backtrackArrays_nodup] at hm
  refine hBack (hp, tl, ()) m Q X ⟨F0, F_cur, h, vs,
    ArrSet h (restartArrs.filter (· ∉ backtrackArrays)) vs ⋆ emp ⋆ R,
    hok, by framecalc, fun h' vs' m' hbp hm' => ?_⟩
  have hrest : ArrSet h' (restartArrs.filter (· ∉ backtrackArrays)) vs' =
      ArrSet h (restartArrs.filter (· ∉ backtrackArrays)) vs := by
    rw [ArrSet.congr_hdr (by rw [hbp.hdr_eq])]
    apply ArrSet.congr_vals
    intro a ha
    exact hbp.unowned_eq a (by simpa using (List.mem_filter.mp ha).2)
  exact hQ h' vs' m' hbp rfl (by
    rw [ArrSet.carve backtrackArrays backtrackArrays_sub_restart restartArrs_nodup
      backtrackArrays_nodup, hrest]
    framecalc)

public theorem swWm4Get_of_small {Γ : Env}
    (hGet : Γ.Has "kissat_get_watermark4" getWatermark4Spec) :
    Γ.Has "kissat_get_watermark4" (swWm4GetSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, rfl, hm, hQ⟩
  exact hGet (hp, ()) m Q X ⟨ext, Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ emp ⋆ R, hm6,
    by framecalc, fun r hr hm' => hQ r hr (by framecalc using hm')⟩

public theorem swWm4Set_of_small {Γ : Env}
    (hSet : Γ.Has "kissat_set_watermark4" setWatermark4Spec) :
    Γ.Has "kissat_set_watermark4"
      (swWm4SetSpecWith SwitchModeHdrMod SwitchVsEq (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, hgl, rfl, hm, hQ⟩
  refine hSet (hp, v, ()) m Q X ⟨ext, Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ emp ⋆ R, hm6,
    by framecalc, fun ext' m' hext' hm' => ?_⟩
  have hm6' : M6Geom hp ext' := ⟨hm6.cfg, by
    subst hext'; unfold wm4Write
    split
    · rw [List.length_set]; exact hm6.len
    · exact hm6.len⟩
  have hvs : SwitchVsEq vs vs := SwitchVsEq.refl hgl
  have hmod : SwitchModeHdrMod h h :=
    ⟨h.stable, h.mode_tick_lim, h.mode_confl_lim, h.mode_saved_ticks, h.rel_wait, h.rel_u,
      h.rel_v, h.rel_trigger, h.heap_len, h.q_search_idx, h.q_search_stamp, h.switched,
      h.mode_count, h.restart_limit, h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased,
      h.ema_slow_exp, h.tier1, h.tier2, by cases h; rfl⟩
  exact hQ h ext' vs emp m' (CoreHdrEq.refl h) hmod hm6' (fun _ => trivial) hgl rfl rfl rfl rfl
    rfl hvs rfl (by framecalc)

public theorem swHeapUp_of_small {Γ : Env}
    (hUp : Γ.Has "kissat_bubble_up" bubbleUpSpec) :
    Γ.Has "kissat_bubble_up" (swHeapStepSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup] at hm
  have hha : ArrSet h heapArrs vs =
      array (t := i32) h.heap vs.heap ⋆
        (array (t := i32) h.pos vs.pos ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  refine hUp (hp, v, ()) m Q X ⟨h, vs.heap, vs.pos, vs.score,
    ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs ⋆ emp ⋆ R, hok,
    by unfold HeapMem; rw [array64_eq_array]; rw [hha] at hm; framecalc,
    fun hp' ps' m' hhp hps hm' => ?_⟩
  let vs' := { vs with heap := hp', pos := ps' }
  have hrest : ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs := by
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hha' : ArrSet h heapArrs vs' =
      array (t := i32) h.heap hp' ⋆
        (array (t := i32) h.pos ps' ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  unfold HeapMem at hm'; rw [array64_eq_array] at hm'
  exact hQ hp' ps' m' hhp hps rfl (by
    rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup, hha', hrest]
    framecalc)

public theorem swHeapDown_of_small {Γ : Env}
    (hDown : Γ.Has "kissat_bubble_down" bubbleDownSpec) :
    Γ.Has "kissat_bubble_down" (swHeapStepSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup] at hm
  have hha : ArrSet h heapArrs vs =
      array (t := i32) h.heap vs.heap ⋆
        (array (t := i32) h.pos vs.pos ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  refine hDown (hp, v, ()) m Q X ⟨h, vs.heap, vs.pos, vs.score,
    ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs ⋆ emp ⋆ R, hok,
    by unfold HeapMem; rw [array64_eq_array]; rw [hha] at hm; framecalc,
    fun hp' ps' m' hhp hps hm' => ?_⟩
  let vs' := { vs with heap := hp', pos := ps' }
  have hrest : ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs := by
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hha' : ArrSet h heapArrs vs' =
      array (t := i32) h.heap hp' ⋆
        (array (t := i32) h.pos ps' ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  unfold HeapMem at hm'; rw [array64_eq_array] at hm'
  exact hQ hp' ps' m' hhp hps rfl (by
    rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup, hha', hrest]
    framecalc)

public theorem swPushHeap_of_small {Γ : Env}
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    Γ.Has "kissat_push_heap" (swPushHeapSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, rfl, hm, hQ⟩
  rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup] at hm
  have hha : ArrSet h heapArrs vs =
      array (t := i32) h.heap vs.heap ⋆
        (array (t := i32) h.pos vs.pos ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  refine hPush (hp, v, ()) m Q X ⟨h, vs.heap, vs.pos, vs.score,
    ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs ⋆ emp ⋆ R, hok,
    by unfold HeapMem; rw [array64_eq_array]; rw [hha] at hm; framecalc,
    fun hl' hp' ps' m' hhp hps hm' => ?_⟩
  let h' := h.set_heap_len hl'
  let vs' := { vs with heap := hp', pos := ps' }
  have hrest : ArrSet h' (switchModeArrs.filter (· ∉ heapArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs := by
    rw [ArrSet.congr_hdr (cfgEq_set_hl h hl')]
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hha' : ArrSet h' heapArrs vs' =
      array (t := i32) h'.heap hp' ⋆
        (array (t := i32) h'.pos ps' ⋆ (array64 h'.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  unfold HeapMem at hm'; rw [array64_eq_array] at hm'
  exact hQ hl' hp' ps' m' hhp hps rfl (by
    rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup, hha', hrest]
    have hh : h'.heap = h.heap := rfl
    have hp_eq : h'.pos = h.pos := rfl
    have hs : h'.score = h.score := rfl
    rw [hh, hp_eq, hs]
    framecalc)

public theorem swEmaSwap_of_small {Γ : Env}
    (hSwap : Γ.Has "kissat_swap_averages" swapAveragesSpec) :
    Γ.Has "kissat_swap_averages"
      (swEmaSwapSpecWith SwitchModeHdrMod SwitchVsEq (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, old_m, new_m, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hgl, rfl, hm, hQ⟩
  rw [ArrSet.carve extArrs extArrs_sub_switch switchModeArrs_nodup extArrs_nodup] at hm
  have hea : ArrSet h extArrs vs = array (t := i32) h.glue_used vs.glue_used ⋆ emp := rfl
  rw [hea] at hm
  refine hSwap (hp, old_m, new_m, ()) m Q X ⟨h, vs.glue_used,
    ArrSet h (switchModeArrs.filter (· ∉ extArrs)) vs ⋆ emp ⋆ R, hgl, by framecalc,
    fun fb fe sb se gu' m' hpre hinit hm' => ?_⟩
  let st' := if new_m ≠ 0#64 then 1#64 else 0#64
  let h' := ((((h.set_stable st').set_ema_fast_biased fb).set_ema_fast_exp
    fe).set_ema_slow_biased sb).set_ema_slow_exp se
  let vs' := { vs with glue_used := gu' }
  have hc' : h.CfgEq h' := rfl
  have hmod : SwitchModeHdrMod h h' :=
    ⟨st', h.mode_tick_lim, h.mode_confl_lim, h.mode_saved_ticks, h.rel_wait, h.rel_u,
      h.rel_v, h.rel_trigger, h.heap_len, h.q_search_idx, h.q_search_stamp, h.switched,
      h.mode_count, h.restart_limit, fb, fe, sb, se, h.tier1, h.tier2, by cases h; rfl⟩
  have hst' : h'.stable = st' := by cases h; rfl
  have hvs : SwitchVsEq vs vs' :=
    ⟨rfl, rfl, rfl, rfl, rfl, hinit.1, hpre,
      fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl⟩
  have hrest : ArrSet h' (switchModeArrs.filter (· ∉ extArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ extArrs)) vs := by
    rw [ArrSet.congr_hdr hc']; apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hea' : ArrSet h' extArrs vs' = array (t := i32) h.glue_used gu' ⋆ emp := rfl
  exact hQ h' vs' emp m' (CoreHdrEq.of_switchModeHdrMod hmod) hmod rfl hvs hpre hinit hst'
    rfl (by
      rw [ArrSet.carve extArrs extArrs_sub_switch switchModeArrs_nodup extArrs_nodup, hea', hrest]
      framecalc)

public theorem swDrInit_of_small {Γ : Env}
    (hDr : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec) :
    Γ.Has "kissat_decision_rate_init" (swDrInitSpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, rfl, hm, hQ⟩
  exact hDr (hp, ()) m Q X ⟨h, ext, ArrSet h switchModeArrs vs ⋆ emp ⋆ R, hm6, by framecalc,
    fun ext' m' hg' hi' hp' hm' => hQ ext' m' hg' hi' hp' rfl (by framecalc)⟩

@[expose] public def swSyncTierSpecWith (PHdr : FullHdr → FullHdr → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (F R : Mem 64 → Prop),
      M6Geom hp ext ∧ HInv hp h vs F ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (m' : Mem 64),
        CoreHdrEq h h' → PHdr h h' → M6Geom hp ext' →
        HInv hp h' vs F →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs ⋆ F ⋆ R) m' →
        Q () m'

private theorem m6InitExt_len (sw : BitVec 64) : (m6InitExt sw).length = 288 := by
  dsimp only [m6InitExt, Config.m6ExtWords]
  simp only [List.length_set, List.length_replicate]

public theorem swSyncTier_of_small {Γ : Env}
    (hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec) :
    Γ.Has "kissat_sync_tier_limits"
      (swSyncTierSpecWith SwitchModeHdrMod (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, rfl, hm, hQ⟩
  refine hSync (hp, ()) m Q X ⟨h, ext, ArrSet h switchModeArrs vs ⋆ emp ⋆ R, hm6,
    by framecalc, fun m' hm' => ?_⟩
  let ext' := m6Ensure h.switched ext
  let h' := syncTierHdr h.switched h ext
  have hm6' : M6Geom hp ext' := ⟨hm6.cfg, by
    dsimp [ext', m6Ensure]; split
    · exact hm6.len
    · exact m6InitExt_len h.switched⟩
  have hmod : SwitchModeHdrMod h h' := by
    dsimp only [h', syncTierHdr]
    exact switchModeHdrMod_set_tier12 (switchModeHdrMod_refl h) _ _
  have hcfg : h.CfgEq h' := switchModeHdrMod_cfgEq hmod
  exact hQ h' ext' m' (CoreHdrEq.of_switchModeHdrMod hmod) hmod hm6' rfl
    (by rw [← ArrSet.congr_hdr hcfg]; framecalc)

public theorem swGet64_of_small {Γ : Env}
    (hGet : Γ.Has "kissat_ext_get64" extGet64Spec) :
    Γ.Has "kissat_ext_get64" (swGet64SpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hgl, rfl, hm, hQ⟩
  rw [ArrSet.carve extArrs extArrs_sub_switch switchModeArrs_nodup extArrs_nodup] at hm
  have hea : ArrSet h extArrs vs = array (t := i32) h.glue_used vs.glue_used ⋆ emp := rfl
  rw [hea] at hm
  exact hGet (hp, idx, ()) m Q X ⟨h, vs.glue_used,
    ArrSet h (switchModeArrs.filter (· ∉ extArrs)) vs ⋆ emp ⋆ R, hgl, by framecalc, hQ⟩

public theorem swSet64_of_small {Γ : Env}
    (hSet : Γ.Has "kissat_ext_set64" extSet64Spec) :
    Γ.Has "kissat_ext_set64" (swSet64SpecWith (fun _ _ _ F => F = emp)) := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hgl, rfl, hm, hQ⟩
  rw [ArrSet.carve extArrs extArrs_sub_switch switchModeArrs_nodup extArrs_nodup] at hm
  have hea : ArrSet h extArrs vs = array (t := i32) h.glue_used vs.glue_used ⋆ emp := rfl
  rw [hea] at hm
  refine hSet (hp, idx, val, ()) m Q X ⟨h, vs.glue_used,
    ArrSet h (switchModeArrs.filter (· ∉ extArrs)) vs ⋆ emp ⋆ R, hgl, by framecalc,
    fun m' hm' => ?_⟩
  let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val else vs.glue_used
  let vs' := { vs with glue_used := gu' }
  have hrest : ArrSet h (switchModeArrs.filter (· ∉ extArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ extArrs)) vs := by
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hea' : ArrSet h extArrs vs' = array (t := i32) h.glue_used gu' ⋆ emp := rfl
  exact hQ m' rfl (by
    rw [ArrSet.carve extArrs extArrs_sub_switch switchModeArrs_nodup extArrs_nodup, hea', hrest]
    framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Restart
