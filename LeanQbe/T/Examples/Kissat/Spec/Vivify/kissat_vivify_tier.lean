/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_tier` (`Spec.Vivify.kissat_vivify_tier`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Small-footprint `ArrSet` (`29` arrays + `M6HdrExt`) specification of
`kissat_vivify_tier(h, tier_mode, budget, tick_lim)`: collects, counts, sorts, and vivifies
one tier with watermark tick cap while preserving `h->probing` and `M6HdrExt` invariants. -/
@[expose] def vivifyTierSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, _tier_mode, budget, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivFullArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      VivLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      VivMrkZero h.max_vars.toNat vs.mark ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' →
        M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext') →
        DenseHdrBounds h' →
        ArrLensOk h' vivFullArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        VivMrkZero h'.max_vars.toNat vs'.mark →
        h'.dense_mode = 0#64 →
        (h.cur_level = 0#64 → h'.cur_level = 0#64) →
        h'.probing = h.probing →
        (budget ≠ 0#64 → h'.cur_level = 0#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        ((h.oom = 0#64 → DenseWatchLargeOk h vs) → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        (∀ a, a ∉ vivFullArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem vivifyTierSpec_xfree : Spec.XFree vivifyTierSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
