/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor` (`Spec.Factor.kissat_factor`)

Small-footprint `30`-array contract for `kissat_factor(h, budget)` (`0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `30`-array (`factorAllArrs`) contract for `kissat_factor(h, budget)`: runs
the dense-mode BVA factoring heap loop, flushes large watches back into standard dense format,
and returns `1#64` while preserving `Level0WitnessInv`, `ArenaVarsNodup`, zeroed marks, and
monotone `cur_vars`, `trail_end`, `arena_len`, and `arenaClauseRefs`. -/
@[expose] def factorSpec : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorAllArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      MrkZero h vs ∧ LmZero h vs ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h factorAllArrs vs ⋆ R) m ∧
      ∀ (res : BitVec 64)
        (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
          qcs' qsi' qss' asz' rsz' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
          inc' oom' bva' qcs' qsi' qss' asz' rsz'
        FactorHdrBounds h' →
        ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' →
        Q (res, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
