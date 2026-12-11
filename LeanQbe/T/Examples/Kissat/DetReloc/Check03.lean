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

public section

@[expose] def shard03Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

@[expose] def shard03Hints : Sym → BlockHints
  | "kissat_flush_delayed_slow" =>
      ((((Trie.empty
        |>.insert 0 [kScal, kDataPtr])
        |>.insert 1 [kDataPtr])
        |>.insert 3 [kDataPtr])
        |>.insert 5 [kDataPtr])
  | "kissat_propagate_ignore_hot" =>
      ((((((((((((((Trie.empty
        |>.insert 0 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 2
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 2 1),
            kScal])
        |>.insert 5 [kDataPtr, kScal])
        |>.insert 8 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, kScal, kScal])
        |>.insert 14 [kDataPtr, .scal (.range 0 2 1), kScal, kScal])
        |>.insert 17 [.scal (.range 0 2 1)])
        |>.insert 20
          [kScal, kScal, kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal, kScal,
            kScal, .scal (.range 0 1 1), kScal])
        |>.insert 21
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 1 1), kScal, kScal,
            kScal, kScal, kScal])
        |>.insert 22
          [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal, .scal (.range 0 1 1)])
        |>.insert 25 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
        |>.insert 33 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 34 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 43 [kScal, .scal (.range 0 4294967295 1), kScal])
  | "kissat_search_propagate" =>
      ((((((((((((((Trie.empty
        |>.insert 1 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 2
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 2 1),
            kScal])
        |>.insert 5 [kDataPtr, kScal])
        |>.insert 9 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 13 [kDataPtr, kScal, kScal, kScal])
        |>.insert 15 [kDataPtr, .scal (.range 0 2 1), kScal, kScal])
        |>.insert 18 [.scal (.range 0 2 1)])
        |>.insert 21
          [kScal, kScal, kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal, kScal,
            kScal, .scal (.range 0 1 1), kScal])
        |>.insert 22
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 1 1), kScal, kScal,
            kScal, kScal, kScal])
        |>.insert 23
          [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal, .scal (.range 0 1 1)])
        |>.insert 26 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
        |>.insert 33 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 34 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 41 [kScal, .scal (.range 0 4294967295 1), kScal])
  | "kissat_propagate_beyond_conflicts" =>
      ((((((((((Trie.empty
        |>.insert 0 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 2
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 2 2),
            kScal])
        |>.insert 5 [kDataPtr, kScal])
        |>.insert 8 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, kScal, kScal])
        |>.insert 14 [kDataPtr, .scal (.range 0 2 2), kScal, kScal])
        |>.insert 17 [.scal (.range 0 2 2)])
        |>.insert 20
          [kScal, kScal, kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal, kScal,
            kScal, kScal])
        |>.insert 22 [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal, kScal])
        |>.insert 25 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
  | "kissat_sort_reducibles" =>
      (((Trie.empty
        |>.insert 4 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 9 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 12 [kDataPtr])
  | _ => .empty

private theorem s03_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (PropSearch.fns.take 5) = true := by
  t_kernel_rfl

private theorem s03_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      ((PropSearch.fns.drop 5).take 2) = true := by
  t_kernel_rfl

private theorem s03_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (PropSearch.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints PropSearch.fns = true :=
  fnsRelocChecked_take_drop 5 s03_0_0 <|
  fnsRelocChecked_drop_split 5 2 s03_0_1 s03_0_2

private theorem s03_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Parse.fns = true := by
  t_kernel_rfl

private theorem s03_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Collect.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      ((Collect.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s03_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (Collect.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s03_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Collect.fns = true :=
  fnsRelocChecked_take_drop 7 s03_2_0 <|
  fnsRelocChecked_drop_split 7 7 s03_2_1 s03_2_2

private theorem s03_3_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Compact.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_3_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Compact.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Compact.fns = true :=
  fnsRelocChecked_take_drop 7 s03_3_0 s03_3_1

private theorem s03_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Reduce.fns = true := by
  t_kernel_rfl

theorem shard03_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints shard03Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append s03_0 s03_1)
        s03_2)
      s03_3)
    s03_4

end

end LeanQbe.T.Examples.Kissat.DetReloc
