/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.FastInterp.Tier3.Core
public import LeanQbe.T.FastInterp.Tier3.CoreLemmas
public import LeanQbe.T.FastInterp.Tier3.Elab
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Kitten
meta import LeanQbe.T.Examples.Kissat.Src.Heap
meta import LeanQbe.T.Examples.Kissat.Src.Deduce
meta import LeanQbe.T.Examples.Kissat.Src.Minimize
meta import LeanQbe.T.Examples.Kissat.Src.Decide
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import LeanQbe.T.Examples.Kissat.Src.Kitten

/-!
# Tier-3 Compiled Hot Kissat Functions (`LeanQbe.T.Examples.FastInterp.KissatTier3`)

Compiles Kissat's hottest inner-loop functions directly via `tier3_fn!` into pure-Lean unboxed
`UInt64` + `T3Mem` block-dispatch loops with kernel-checked `<fn>T3_refines` theorems (`<= std3`,
`0` `sorry`/`unsafe`/`partial`/`maxHeartbeats`):
1. `kissat_bubble_up` (`Src.Heap`): VSIDS binary max-heap sift-up (call-free).
2. `kissat_bubble_down` (`Src.Heap`): VSIDS binary max-heap sift-down (call-free).
3. `kissat_minimize_mark` (`Src.Minimize`): recursive minimization mark & trail push (call-free).
4. `kissat_analyze_literal` (`Src.Deduce`): 1-UIP conflict literal analysis step (call-free).
5. `kissat_sort_deduced_clause` (`Src.Minimize`): insertion/counting sort of learnt clause (free).
6. `kissat_next_decision_variable` (`Src.Decide`): VSIDS/VMTF next decision variable (cold `.call`).
7. `kissat_search_propagate` (`Src.PropSearch`): hot BCP 2-watch scan & assign loop (cold `.call`).
8. `kitten_propagate` (`Src.Kitten`): Kitten sweeping sub-solver BCP loop (call-free).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.FastInterp.KissatTier3

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.Tier3
open LeanQbe.T.Examples.Kissat.Src

tier3_fn! kissatBubbleUpT3 := Heap.kissat_bubble_up
tier3_fn! kissatBubbleDownT3 := Heap.kissat_bubble_down
tier3_fn! kissatMinimizeMarkT3 := Minimize.kissat_minimize_mark
tier3_fn! kissatAnalyzeLiteralT3 := Deduce.kissat_analyze_literal
tier3_fn! kissatSortDeducedClauseT3 := Minimize.kissat_sort_deduced_clause
tier3_fn! kissatNextDecisionVarT3 := Decide.kissat_next_decision_variable
tier3_fn! kissatSearchPropagateT3 := PropSearch.kissat_search_propagate
tier3_fn! kittenPropagateT3 := Kitten.kitten_propagate

end LeanQbe.T.Examples.FastInterp.KissatTier3
