/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Restart
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 04 (`Deduce`, `Minimize`, `Learn`, `Analyze`, `Decide`, `Restart`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard04Fns : List Fn :=
  Deduce.fns ++ Minimize.fns ++ Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns

def shard04Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl Restart.fns (fun _ => .empty) 12 true

end

private theorem s04_deduce :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Deduce.fns = true := by
  t_kernel_rfl

private theorem s04_minimize :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Minimize.fns = true := by
  t_kernel_rfl

private theorem s04_learn :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Learn.fns = true := by
  t_kernel_rfl

private theorem s04_analyze :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Analyze.fns = true := by
  t_kernel_rfl

private theorem s04_decide :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Decide.fns = true := by
  t_kernel_rfl

private theorem s04_restart :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Restart.fns = true := by
  t_kernel_rfl

public theorem shard04_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints shard04Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s04_deduce s04_minimize) s04_learn)
        s04_analyze)
      s04_decide)
    s04_restart

end LeanQbe.T.Examples.Kissat.DetReloc
