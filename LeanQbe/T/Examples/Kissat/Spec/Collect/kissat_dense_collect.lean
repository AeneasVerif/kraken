/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_dense_collect` (`Spec.Collect.kissat_dense_collect`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `2`-array (`collectDenseArrs`) specification of `kissat_dense_collect(h)`:
compacts non-garbage clauses (`sz ≥ 2` / `sz ≥ 3`) to the front of `arena`, clears `PH_SHRK`,
resets `last_learned` to `0xFFFFFFFF`, resets `arena_garbage := 0`, and preserves `ArenaClausesInv`,
`ArenaVarsNodup`, and `LastLearnedWf`. -/
@[expose] def denseCollectSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h collectDenseArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h collectDenseArrs vs ⋆ R) m ∧
      ∀ (alen' fred' ni' nr' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((((h.set_arena_len alen').set_arena_garbage 0#64).set_first_reducible
          fred').set_num_irred ni').set_num_redundant nr'
        let vs' := (vs.set .arena ar').set .last_learned ll'
        alen'.toNat ≤ h.arena_cap.toNat →
        ArrLensOk h' collectDenseArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat alen'.toNat ar' →
        ArenaVarsNodup alen'.toNat ar' →
        LastLearnedWf alen'.toNat ar' ll' →
        FirstReducibleOk alen'.toNat fred' ar' →
        (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen'.toNat) ar') →
        (∀ r ∈ arenaClauseRefs ar' alen'.toNat,
          arenaClauseGarb ar' r = false ∧
          (arenaHdr ar' r &&& 0x00800000#32) = 0#32) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectDenseArrs vs' ⋆ R) m' →
        Q () m'

theorem denseCollectSpec_xfree : Spec.XFree denseCollectSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
