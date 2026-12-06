/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 03 (`PropSearch`, `Parse`, `Collect`, `Compact`, `Reduce`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard03Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

def propLoopHints (i0 i1 i2 i3 i4 : Nat) : BlockHints :=
  (((((Trie.empty
    |>.insert i0 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
    |>.insert i1 [kDataPtr, kScal])
    |>.insert i2 [kDataPtr, kScal, kScal, kScal, kScal])
    |>.insert i3 [kDataPtr, kScal, kScal, kScal])
    |>.insert i4 [kDataPtr, kScal, kScal, kScal])

def shard03Hints : Sym → BlockHints
  | "kissat_flush_delayed_slow" =>
      ((((Trie.empty
        |>.insert 0 [kScal, kDataPtr])
        |>.insert 1 [kDataPtr])
        |>.insert 3 [kDataPtr])
        |>.insert 5 [kDataPtr])
  | "kissat_propagate_ignore_hot" => propLoopHints 0 5 8 11 13
  | "kissat_propagate_ignore" => propLoopHints 0 5 8 11 13
  | "kissat_search_propagate" => propLoopHints 1 5 9 12 14
  | "kissat_propagate_beyond_conflicts" => propLoopHints 0 5 8 11 13
  | "kissat_sort_reducibles" =>
      (((Trie.empty
        |>.insert 4 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 9 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 12 [kDataPtr])
  | _ => .empty

end

private theorem s03_prop_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (PropSearch.fns.take 4) = true := by
  t_kernel_rfl

private theorem s03_prop_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (PropSearch.fns.drop 4) = true := by
  t_kernel_rfl

private theorem s03_parse :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Parse.fns = true := by
  t_kernel_rfl

private theorem s03_collect_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Collect.fns.take 8) = true := by
  t_kernel_rfl

private theorem s03_collect_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Collect.fns.drop 8) = true := by
  t_kernel_rfl

private theorem s03_compact_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Compact.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_compact_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Compact.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_reduce :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Reduce.fns = true := by
  t_kernel_rfl

public theorem shard03_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints shard03Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_take_drop 4 s03_prop_a s03_prop_b) s03_parse)
        (fnsRelocChecked_take_drop 8 s03_collect_a s03_collect_b))
      (fnsRelocChecked_take_drop 7 s03_compact_a s03_compact_b))
    s03_reduce

end LeanQbe.T.Examples.Kissat.DetReloc
