/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_try_literal` (`Spec.Factor.kissat_factor_try_literal`)

Small-footprint `28`-array contract for `kissat_factor_try_literal(h, f0, init_cv)`
(`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `28`-array (`factorTryLitArrs`) contract for
`kissat_factor_try_literal(h, f0, init_cv)`: tries bounded-variable addition starting from root
literal `f0`, clearing temporary marks and returning `true` iff `kissat_factor_commit`
succeeded with a strictly increased variable count and valid `FactorBvaCommittedOk` rows. -/
@[expose] def factorTryLiteralSpec : Spec [i64, i32, i64] [.bool] :=
  fun (hp, f0, _init_cv, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorTryLitArrs vs ∧
      FactorWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      MrkZero h vs ∧ LmZero h vs ∧
      h.dense_mode ≠ 0#64 ∧
      f0.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool)
        (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
          asz' rsz' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
          inc' oom' bva' asz' rsz'
        FactorHdrBounds h' →
        ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true →
          h.cur_vars.toNat < h'.cur_vars.toNat ∧
          ∃ bk, FactorBvaCommittedOk h' vs' bk) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
