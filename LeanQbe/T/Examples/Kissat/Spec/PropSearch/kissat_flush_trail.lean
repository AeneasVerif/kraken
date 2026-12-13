/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base

/-!
# Specification of `kissat_flush_trail` (`Spec.PropSearch.kissat_flush_trail`)

(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`, `1` `: Spec` decl.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`22`-array `flushTrailArrs` + `M6HdrExt`) specification of
`kissat_flush_trail(h)`. -/
@[expose] public def flushTrailSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h flushTrailArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (FlushTrailM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' →
        M6ExtStep h ext ext' →
        FlushTrailHdrPres h h' →
        PropSearchHdrBounds h' →
        ArrLensOk h' flushTrailArrs vs' →
        (∀ a, a ∉ flushTrailArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (r ≠ 20#64 → CoreWitnessInv F0 F_cur h' vs') →
        (r = 20#64 → CoreWitnessInv F0 F_cur h' vs') →
        ((DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') ∧
          (h'.oom = 0#64 → DenseWatchLargeOk h' vs')) →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h.inconsistent = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          (vs.level[l / 2]?.getD 0#32).toNat = 0 →
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (h.cur_level = 0#64 → h.inconsistent = 0#64 →
          (∀ l < 2 * h.cur_vars.toNat,
            vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) ∧
          (r ≠ 1#64 → PropTrailExt h h' vs vs' ∧ PropTrailRsnsPres h vs vs')) →
        (h.delayed_cap = 0#64 → vs'.delayed = vs.delayed) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64 ∧
          (h.inconsistent = 0#64 → h'.cur_level = 0#64) ∧
          (h.cur_level = 0#64 → h'.cur_level = 0#64)) →
        (r = 0#64 → h'.cur_level = 0#64 ∧ h'.inconsistent = 0#64 ∧
          (h'.oom ≠ 0#64 ∨ h'.fuel = 0#64)) →
        (r = 1#64 → h'.cur_level = 0#64 ∧ h'.trail_end = 0#64 ∧ h'.propagated = 0#64 ∧
          h'.oom = 0#64 ∧ h'.unflushed = 0#64 ∧ h'.inconsistent = 0#64 ∧
          h'.confl_type = 0#64 ∧ h'.confl_ref = 0xFFFFFFFF#64 ∧
          (h.cur_level = 0#64 → h.propagated.toNat < h.trail_end.toNat →
            h'.fuel.toNat < h.fuel.toNat)) →
        (FlushTrailM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem flushTrailSpec_xfree : Spec.XFree flushTrailSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
