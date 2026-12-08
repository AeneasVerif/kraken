/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Restart
import LeanQbe.T.FlatLemmas

/-!
# Kissat40 No-Search3 Call Check Shard `2` (`Collect..Restart`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public def k40NoS3S2Fns : List Fn :=
  Collect.fns ++ Compact.fns ++ Reduce.fns ++ Deduce.fns ++ Minimize.fns ++
    Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns

public theorem k40_noSearch3_s2 :
    (k40NoS3S2Fns.all fun fn =>
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem k40_disj_s2 :
    (k40NoS3S2Fns.map Fn.name).all (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by
  t_kernel_rfl

public theorem k40_noS3Names_s2 :
    (k40NoS3S2Fns.map Fn.name).all (fun n => !kissatSearch3Names.contains n) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
