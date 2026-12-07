/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.FlatLemmas

/-!
# Kissat40 No-Search3 Call Check Shard `5` (`Definition..Walk`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public def k40NoS3S5Fns : List Fn :=
  Definition.fns ++ Eliminate.fns ++ Factor.fns ++ Reorder.fns ++ Probe.fns ++ Walk.fns

public theorem k40_noSearch3_s5 :
    (k40NoS3S5Fns.all fun fn =>
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem k40_disj_s5 :
    (k40NoS3S5Fns.map Fn.name).all (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by
  t_kernel_rfl

public theorem k40_noS3Names_s5 :
    (k40NoS3S5Fns.map Fn.name).all (fun n => !kissatSearch3Names.contains n) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
