/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_forward_mark_removed_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Upstream Small-Footprint Callee Contracts for `Proofs.Sweep` (`Proofs.Sweep.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `FullMem`,
zero `public section`. Provides:
1. Full-strength `ArrSet`-compatible Kitten contracts (`sweepKittenInitSpec`,
   `sweepKittenAddClauseSpec`, `sweepKittenSolveSpec`) matching `Proofs.Kitten.*_full_wp`.
2. Small-footprint external contracts for `Congruence.kissat_congruence_find` (`congFindSpec`)
   and re-exported `Proofs.Dense.pushWatchSpec` for `Watch.kissat_push_watch`.
3. `sweepDeps : List SpecEntry` covering all `15` external callees of `Src.Sweep`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `ArrSet`-Compatible Full-Strength Kitten Specs (`init`, `add_clause`, `solve`) -/

/-- Small-footprint `FullMem`-free contract for `kitten_init(hp, nv)` matching
`Proofs.Kitten.kitten_init_full_wp` (preserves all arrays outside `{glue_used, scratch_buf}`). -/
@[expose] public def sweepKittenInitSpec : Spec [i64, i32] [] :=
  fun (hp, nv, ()) m Q _ =>
    ∃ (h : FullHdr) (gu scr : List (BitVec 32)) (R : Mem 64 → Prop),
      gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      kittenMinScr ≤ h.scratch_cap.toNat ∧ nv.toNat ≤ kittenMaxVars h.scratch_cap.toNat ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenInitFullPost h nv gu scr gu' scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q () m'

private theorem sweepKittenInitSpec_xfree : Spec.XFree sweepKittenInitSpec := by xfree

/-- Small-footprint `FullMem`-free contract for `kitten_add_clause(hp, lits_ptr, sz)` matching
`Proofs.Kitten.kitten_add_clause_full_wp` (carries `gu_other` and `hwm_mono`). -/
@[expose] public def sweepKittenAddClauseSpec : Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (P : (Nat → Bool) → Prop) (gu scr xs : List (BitVec 32)) (R : Mem 64 → Prop),
      kittenMinScr ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvl = 0#32 ∧
      sz.toNat ≤ xs.length ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat) ∧
      kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat) ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.scratch_buf scr ⋆ array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenAddClauseFullPost P h.scratch_cap gu scr xs gu' scr' sz ok →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
        Q (ok, ()) m'

private theorem sweepKittenAddClauseSpec_xfree : Spec.XFree sweepKittenAddClauseSpec := by xfree

/-- Small-footprint `FullMem`-free contract for `kitten_solve(hp, tick_lim)` matching
`Proofs.Kitten.kitten_solve_full_wp` (supports arbitrary `nassump` assumptions). -/
@[expose] public def sweepKittenSolveSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenSolveFullPre P h scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenSolveFullPost P h scr scr' r fuel' →
        (Eq ((h.set_fuel fuel').At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

private theorem sweepKittenSolveSpec_xfree : Spec.XFree sweepKittenSolveSpec := by xfree

/-! ## 2. Small-Footprint External Spec for `Congruence.kissat_congruence_find` -/

/-- Small-footprint `1`-array (`repr`) specification of `kissat_congruence_find(repr, l)`. -/
@[expose] public def congFindSpec : Spec [i64, i32] [i32] :=
  fun (repr_ptr, l, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (nlits : Nat) (repr : List (BitVec 32)) (R : Mem 64 → Prop),
      CongReprInv F_cur nlits repr ∧ l.toNat < nlits ∧
      (array (t := i32) repr_ptr repr ⋆ R) m ∧
      ∀ (r : BitVec 32) (repr' : List (BitVec 32)) (m' : Mem 64),
        repr'.length = repr.length → CongReprInv F_cur nlits repr' →
        r.toNat ≤ l.toNat → r.toNat < nlits → LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
        (array (t := i32) repr_ptr repr' ⋆ R) m' → Q (r, ()) m'

public theorem congFindSpec_xfree : Spec.XFree congFindSpec := by xfree

/-! ## 3. Canonical `sweepDeps` Table (`15` Upstream External Callees) -/

private theorem markAddedLiteralSpec_xfree : Spec.XFree markAddedLiteralSpec := by xfree
private theorem addBinRawSpec_xfree : Spec.XFree Clause.addBinRawSpec := by xfree
public theorem assignUnitSpec_xfree : Spec.XFree Clause.assignUnitSpec := by xfree
private theorem kittenSaveCoreToTopSpec_xfree : Spec.XFree kittenSaveCoreToTopSpec := by xfree

/-- Upstream small-footprint dependency table covering all `15` `extern` callees of
`Src.Sweep`. -/
@[expose] public def sweepDeps : List SpecEntry :=
  [ ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩
  , ⟨"kissat_arena_next", [i64, i32], [i32], arenaNextSpec, true⟩
  , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_new_binary_clause_raw", [i64, i32, i32], [i64], Clause.addBinRawSpec, true⟩
  , ⟨"kissat_assign_unit", [i64, i32], [.bool], Clause.assignUnitSpec, true⟩
  , ⟨"kissat_count_occurrences", [i64, i32, i64], [i64], countOccurrencesSpec, true⟩
  , ⟨"kissat_dense_propagate", [i64], [.bool], densePropagateSpec, true⟩
  , ⟨"kissat_congruence_find", [i64, i32], [i32], congFindSpec, true⟩
  , ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩
  , ⟨"kitten_init", [i64, i32], [], sweepKittenInitSpec, true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], sweepKittenAddClauseSpec, true⟩
  , ⟨"kitten_save_core_to_top", [i64, i32], [i32], kittenSaveCoreToTopSpec, true⟩
  , ⟨"kitten_solve", [i64, i64], [i64], sweepKittenSolveSpec, true⟩
  , ⟨"kitten_flip_literal", [i64, i32], [.bool], kittenFlipLiteralFullSpec, true⟩
  , ⟨"kissat_forward_mark_removed_clause", [i64, i32], [],
      forwardMarkRemovedClauseSpec, true⟩ ]

public theorem has_kissat_mark_added_literal {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 0) (by decide))
    markAddedLiteralSpec_xfree

public theorem has_kissat_arena_next {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_arena_next" arenaNextSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 1) (by decide)) arenaNextSpec_xfree

public theorem has_kissat_push_watch {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_push_watch" pushWatchSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 2) (by decide)) pushWatchSpec_xfree

public theorem has_kissat_new_binary_clause_raw {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_new_binary_clause_raw" Clause.addBinRawSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 3) (by decide)) addBinRawSpec_xfree

public theorem has_kissat_assign_unit {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_assign_unit" Clause.assignUnitSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 4) (by decide)) assignUnitSpec_xfree

public theorem has_kissat_count_occurrences {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_count_occurrences" countOccurrencesSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 5) (by decide))
    countOccurrencesSpec_xfree

public theorem has_kissat_dense_propagate {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_dense_propagate" densePropagateSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 6) (by decide))
    densePropagateSpec_xfree

public theorem has_kissat_congruence_find {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_congruence_find" congFindSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 7) (by decide)) congFindSpec_xfree

public theorem has_kitten_max_vars {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 8) (by decide)) (by xfree)

public theorem has_kitten_init {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kitten_init" sweepKittenInitSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 9) (by decide))
    sweepKittenInitSpec_xfree

public theorem has_kitten_add_clause {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 10) (by decide))
    sweepKittenAddClauseSpec_xfree

public theorem has_kitten_save_core_to_top {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 11) (by decide))
    kittenSaveCoreToTopSpec_xfree

public theorem has_kitten_solve {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kitten_solve" sweepKittenSolveSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 12) (by decide))
    sweepKittenSolveSpec_xfree

public theorem has_kitten_flip_literal {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 13) (by decide)) (by xfree)

public theorem has_kissat_forward_mark_removed_clause {Γ : Env} (h : Γ.Sat sweepDeps) :
    Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec :=
  Env.Sat.has h (List.getElem_mem (l := sweepDeps) (n := 14) (by decide))
    forwardMarkRemovedClauseSpec_xfree

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
