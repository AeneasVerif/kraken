/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_activate_literal
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_clause
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_tumble_finish
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_dimacs_body_impl
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_dimacs_body

/-!
# Canonical Upward-Only Certificate Hub for `Parse` (`Proofs.Parse`)

Assembles `SegCert deps Src.Parse.fns Spec.Parse.specs` from the `5` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Parse.*` (`set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Parse
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Parse

/-- Small-footprint upstream specification table covering all external callees of `Src.Parse`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Dimacs.specs ++ Spec.Float64.specs ++ Spec.Heap.specs ++
    [ ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩
    , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
    , ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateParseSpec, true⟩
    , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Parse.specs.map SpecEntry.sig = Src.Parse.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Parse.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Parse.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Parse.fns Spec.Parse.specs := by
  intro Γ hDeps hOwn
  have hDm : Γ.Sat Spec.Dimacs.specs := fun e he => hDeps e (by simp [deps, he])
  have hF64 : Γ.Sat Spec.Float64.specs := fun e he => hDeps e (by simp [deps, he])
  have hHp : Γ.Sat Spec.Heap.specs := fun e he => hDeps e (by simp [deps, he])
  have hInv := Spec.Float64.has_f64u_inv_u64 hF64
  have hSub := Spec.Float64.has_f64u_sub hF64
  have hPush := Spec.Heap.has_kissat_push_heap hHp
  have hNextLit := Spec.Dimacs.has_kissat_next_lit hDm
  have hSkip := Spec.Dimacs.has_kissat_skip_clause hDm
  have hWs := Spec.Dimacs.has_kissat_skip_ws_comments hDm
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    hDeps.has (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hNew : Γ.Has "kissat_new_clause" newClauseSpec :=
    hDeps.has (e := ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateParseSpec :=
    hDeps.has (e := ⟨"kissat_search_propagate", [i64], [i64], searchPropagateParseSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
    hDeps.has (e := ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    hDeps.has (e := ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hAct : Γ.Has "kissat_activate_literal" activateLiteralSpec :=
    hOwn.has (e := ⟨"kissat_activate_literal", [i64, i32], [], activateLiteralSpec, true⟩)
      (by simp [Spec.Parse.specs]) (by xfree)
  have hClause : Γ.Has "kissat_parse_clause" parseClauseSpec :=
    hOwn.has (e := ⟨"kissat_parse_clause", [i64, i64], [i64], parseClauseSpec, true⟩)
      (by simp [Spec.Parse.specs]) (by xfree)
  have hTumble : Γ.Has "kissat_tumble_finish" tumbleFinishSpec :=
    hOwn.has (e := ⟨"kissat_tumble_finish", [i64], [], tumbleFinishSpec, true⟩)
      (by simp [Spec.Parse.specs]) (by xfree)
  have hBodyImpl : Γ.Has "kissat_parse_dimacs_body_impl" parseDimacsBodyImplSpec :=
    hOwn.has
      (e := ⟨"kissat_parse_dimacs_body_impl", [i64, i64], [i64], parseDimacsBodyImplSpec, true⟩)
      (by simp [Spec.Parse.specs]) (by xfree)
  simp only [Src.Parse.fns, Spec.Parse.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_activate_literal_wp Γ hInv hSub hPush hMark⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_parse_clause_wp Γ hNextLit hAct hAssign hNew⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_tumble_finish_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_parse_dimacs_body_impl_wp hSkip hWs hClause hTumble hProp hDefrag⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_parse_dimacs_body_wp hBodyImpl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Parse
