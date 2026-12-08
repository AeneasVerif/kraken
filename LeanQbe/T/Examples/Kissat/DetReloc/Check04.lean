/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Restart
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 04
Subsystems: `Deduce`, `Minimize`, `Learn`, `Analyze`, `Decide`, `Restart`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def shard04Fns : List Fn :=
  Deduce.fns ++ Minimize.fns ++ Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns

@[expose] def shard04Hints : Sym → BlockHints
  | "kissat_switch_search_mode" =>
      Trie.empty.insert 1 [.scal (.range 0 1 1)]
  | _ => .empty

private theorem s04_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Deduce.fns = true := by
  t_kernel_rfl

private theorem s04_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Minimize.fns = true := by
  t_kernel_rfl

private theorem s04_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Learn.fns = true := by
  t_kernel_rfl

private theorem s04_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Analyze.fns = true := by
  t_kernel_rfl

private theorem s04_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Decide.fns = true := by
  t_kernel_rfl

private theorem s04_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Restart.fns = true := by
  t_kernel_rfl

theorem shard04_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints shard04Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s04_0 s04_1)
          s04_2)
        s04_3)
      s04_4)
    s04_5

end

end LeanQbe.T.Examples.Kissat.DetReloc
