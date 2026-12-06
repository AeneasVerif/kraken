/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 03 (`PropSearch`, `Parse`, `Collect`, `Compact`, `Reduce`)

Derives all CFG `BlockHints` (including the BCP propagation loops in `PropSearch` and
`kissat_sort_reducibles` in `Reduce`) via untrusted CFG inference (`inferHintsForFns`),
eliminating hardcoded block-ID literals.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard03Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

def shard03Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl (PropSearch.fns ++ Reduce.fns)

end

private theorem s03_prop_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 0 PropSearch.fns) = true := by
  t_kernel_rfl

private theorem s03_prop_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 1 PropSearch.fns) = true := by
  t_kernel_rfl

private theorem s03_parse :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Parse.fns = true := by
  t_kernel_rfl

private theorem s03_collect_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 0 Collect.fns) = true := by
  t_kernel_rfl

private theorem s03_collect_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 1 Collect.fns) = true := by
  t_kernel_rfl

private theorem s03_compact_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 0 Compact.fns) = true := by
  t_kernel_rfl

private theorem s03_compact_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 1 Compact.fns) = true := by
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
          (fnsRelocChecked_parts2 s03_prop_0 s03_prop_1) s03_parse)
        (fnsRelocChecked_parts2 s03_collect_0 s03_collect_1))
      (fnsRelocChecked_parts2 s03_compact_0 s03_compact_1))
    s03_reduce

end LeanQbe.T.Examples.Kissat.DetReloc
