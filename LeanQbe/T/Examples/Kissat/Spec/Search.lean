/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Search` (`Spec.Search`)

Re-exports all `5` per-function `Search` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Search

open LeanQbe.T
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-- Small-footprint (`ArrSet`-framed, `39` arrays + `M6HdrExt` + Option D `CompactCfgCompat`)
specification of `kissat_preprocess(h)`: runs initial lucky assignment, root-level BCP,
sparse garbage collection, dead-variable compaction, and initial probing. -/
@[expose] def preprocessSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint (`ArrSet`-framed, `39` arrays + `M6HdrExt` + Option D `CompactCfgCompat`)
specification of `kissat_simplify(h, do_probe, do_elim)`: backtracks to level `0`, runs optional
probing, bounded variable elimination, and conditional dead-variable compaction. -/
@[expose] def simplifySpec : Spec [i64, .bool, .bool] [i64] :=
  fun (hp, do_probe, _do_elim, ()) m Q _ => SimplifySpecBody hp do_probe m Q

/-- Small-footprint (`ArrSet`-framed, `40` arrays + `M6HdrExt` + Option D `CompactCfgCompat`)
specification of `kissat_search(h)`: main CDCL search loop (lucky check, propagation, conflict
analysis, clause reduction, mode switching, restarts, reordering, rephasing, simplification, and
branching decisions). -/
@[expose] def searchSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ => SearchSpecBody hp m Q

/-- Seeded end-to-end UNSAT-only + deterministic `UnitUnsatTrace` non-vacuity specification of
`kissat_solve_bytes_seeded(cnf_ptr, cnf_len, work_ptr, work_cap, fuel, seed)` over read-only input
`bytes` and caller-owned mutable workspace `region` (via `Spec.UnsatPkg`). -/
@[expose] def solveBytesSeededSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, _seed, ()) (cnfBytes, wlen) =>
      Solver.SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) =>
      Solver.solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, _, ()) (cnfBytes, wlen) (r, ()) () =>
      Solver.SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) _ () =>
      Solver.solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

/-- Canonical UNSAT-only + deterministic `UnitUnsatTrace` non-vacuity specification of
`kissat_solve_bytes(cnf_ptr, cnf_len, work_ptr, work_cap, fuel)`, re-exporting
`Spec.Solver.solveBytesSpec` (`Spec.UnsatPkg`). -/
abbrev solveBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  Solver.solveBytesSpec

/-- Canonical `5`-row `SpecEntry` table matching `Src.Search.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩
  , ⟨"kissat_simplify", [i64, .bool, .bool], [i64], simplifySpec, true⟩
  , ⟨"kissat_search", [i64], [i64], searchSpec, true⟩
  , ⟨"kissat_solve_bytes_seeded",
      [i64, i64, i64, i64, i64, i64], [i64], solveBytesSeededSpec, true⟩
  , ⟨"kissat_solve_bytes",
      [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ _ _ h => h
  · unfold solveBytesSeededSpec Lib.FnContract.toSpec; xfree
  · unfold solveBytesSpec Solver.solveBytesSpec Lib.FnContract.toSpec; xfree

theorem mem_kissat_preprocess :
    ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_simplify :
    ⟨"kissat_simplify", [i64, .bool, .bool], [i64], simplifySpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_search :
    ⟨"kissat_search", [i64], [i64], searchSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_solve_bytes_seeded :
    ⟨"kissat_solve_bytes_seeded",
      [i64, i64, i64, i64, i64, i64], [i64], solveBytesSeededSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_solve_bytes :
    ⟨"kissat_solve_bytes",
      [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_kissat_preprocess {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_preprocess" preprocessSpec :=
  Env.Sat.has h mem_kissat_preprocess (fun _ _ _ _ _ h => h)

theorem has_kissat_simplify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_simplify" simplifySpec :=
  Env.Sat.has h mem_kissat_simplify (fun _ _ _ _ _ h => h)

theorem has_kissat_search {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_search" searchSpec :=
  Env.Sat.has h mem_kissat_search (fun _ _ _ _ _ h => h)

theorem has_kissat_solve_bytes_seeded {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_solve_bytes_seeded" solveBytesSeededSpec :=
  Env.Sat.has h mem_kissat_solve_bytes_seeded
    (by unfold solveBytesSeededSpec Lib.FnContract.toSpec; xfree)

theorem has_kissat_solve_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_solve_bytes" solveBytesSpec :=
  Env.Sat.has h mem_kissat_solve_bytes
    (by unfold solveBytesSpec Solver.solveBytesSpec Lib.FnContract.toSpec; xfree)

theorem solveBytesSeededDualSpec_xfree : Spec.XFree Solver.solveBytesSeededDualSpec := by
  unfold Solver.solveBytesSeededDualSpec Lib.FnContract.toSpec
  xfree

theorem solveBytesDualSpec_xfree : Spec.XFree Solver.solveBytesDualSpec := by
  unfold Solver.solveBytesDualSpec Lib.FnContract.toSpec
  xfree

/-- Dual SAT+UNSAT `5`-row `SpecEntry` table matching `Src.Search.fns` 1-to-1
(`I-1` non-breaking companion to `Spec.Search.specs`). -/
@[expose] def dualSpecs : List SpecEntry :=
  [ ⟨"kissat_preprocess", [i64], [i64], preprocessSpec, true⟩
  , ⟨"kissat_simplify", [i64, .bool, .bool], [i64], simplifySpec, true⟩
  , ⟨"kissat_search", [i64], [i64], searchSpec, true⟩
  , ⟨"kissat_solve_bytes_seeded",
      [i64, i64, i64, i64, i64, i64], [i64], Solver.solveBytesSeededDualSpec, true⟩
  , ⟨"kissat_solve_bytes",
      [i64, i64, i64, i64, i64], [i64], Solver.solveBytesDualSpec, true⟩ ]

theorem dualSpecs_nodup : (dualSpecs.map SpecEntry.name).Nodup := by decide

theorem dualSpecs_noExit : dualSpecs.all SpecEntry.noExit = true := rfl

theorem dualSpecs_xfree : ∀ e ∈ dualSpecs, Spec.XFree e.spec := by
  intro e he
  simp only [dualSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ _ _ h => h
  · exact fun _ _ _ _ _ h => h
  · exact solveBytesSeededDualSpec_xfree
  · exact solveBytesDualSpec_xfree

theorem has_kissat_preprocess_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_preprocess" preprocessSpec :=
  Env.Sat.has h List.mem_cons_self (fun _ _ _ _ _ h => h)

theorem has_kissat_simplify_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_simplify" simplifySpec :=
  Env.Sat.has h (.tail _ List.mem_cons_self) (fun _ _ _ _ _ h => h)

theorem has_kissat_search_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_search" searchSpec :=
  Env.Sat.has h (.tail _ (.tail _ List.mem_cons_self)) (fun _ _ _ _ _ h => h)

theorem has_kissat_solve_bytes_seeded_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_solve_bytes_seeded" Solver.solveBytesSeededDualSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ List.mem_cons_self))) solveBytesSeededDualSpec_xfree

theorem has_kissat_solve_bytes_dual {Γ : Env} (h : Γ.Sat dualSpecs) :
    Γ.Has "kissat_solve_bytes" Solver.solveBytesDualSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    solveBytesDualSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Search
