/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.FlatLemmas

/-!
# Parallel `Trie`-Indexed Name Inclusion Shard (`Vibesat.DetReloc.CheckNames`)

Verifies in `O(n)` via `SymTrie` that every function name in `kissat40PhaseTbl` belongs to
`kissat40Fns.map Fn.name`, running in parallel with `CheckHostS0..1` and `CheckNoS3S0..5`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T

@[expose] public def kissat40Fns : List Fn :=
  Kissat.Src.Float64.fns ++ Kissat.Src.Dimacs.fns ++ Kissat.Src.Limits.fns ++
  Kissat.Src.Arena.fns ++ Kissat.Src.Watch.fns ++ Kissat.Src.Heap.fns ++
  Kissat.Src.Backtrack.fns ++ Kissat.Src.Clause.fns ++ Kissat.Src.Tiers.fns ++
  Kissat.Src.Bump.fns ++ Kissat.Src.Internal.fns ++ Kissat.Src.PropSearch.fns ++
  Kissat.Src.Parse.fns ++ Kissat.Src.Collect.fns ++ Kissat.Src.Compact.fns ++
  Kissat.Src.Reduce.fns ++ Kissat.Src.Deduce.fns ++ Kissat.Src.Minimize.fns ++
  Kissat.Src.Learn.fns ++ Kissat.Src.Analyze.fns ++ Kissat.Src.Decide.fns ++
  Kissat.Src.Restart.fns ++ Kissat.Src.Extend.fns ++ Kissat.Src.Lucky.fns ++
  Kissat.Src.Vivify.fns ++ Kissat.Src.Backbone.fns ++ Kissat.Src.Transitive.fns ++
  Kissat.Src.Substitute.fns ++ Kissat.Src.Dense.fns ++ Kissat.Src.Congruence.fns ++
  Kissat.Src.Kitten.fns ++ Kissat.Src.Sweep.fns ++ Kissat.Src.Forward.fns ++
  Kissat.Src.Gates.fns ++ Kissat.Src.Definition.fns ++ Kissat.Src.Eliminate.fns ++
  Kissat.Src.Factor.fns ++ Kissat.Src.Reorder.fns ++ Kissat.Src.Probe.fns ++
  Kissat.Src.Walk.fns

private def k40SymTrie : Trie (List Sym) :=
  buildSymTrie (kissat40Fns.map Fn.name)

private theorem kissat40PhaseTbl_in_k40Trie :
    (kissat40PhaseTbl.map Prod.fst).all (symTrieContains k40SymTrie) = true := by
  t_kernel_rfl

public theorem kissat40PhaseTbl_mem_k40 {g : Sym} (hg : g ∈ kissat40PhaseTbl.map Prod.fst) :
    g ∈ kissat40Fns.map Fn.name :=
  mem_of_symTrieContains (List.all_eq_true.mp kissat40PhaseTbl_in_k40Trie g hg)

end LeanQbe.T.Examples.Vibesat.DetReloc
