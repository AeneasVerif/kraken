/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Src.Gates
import LeanQbe.T.FlatLemmas

/-!
# Kissat40 No-Search3 Call Check Shard `4` (`Congruence..Gates`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public def k40NoS3S4Fns : List Fn :=
  Congruence.fns ++ Kitten.fns ++ Sweep.fns ++ Forward.fns ++ Gates.fns

public theorem k40_noSearch3_s4 :
    (k40NoS3S4Fns.all fun fn =>
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem k40_disj_s4 :
    (k40NoS3S4Fns.map Fn.name).all (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by
  t_kernel_rfl

public theorem k40_noS3Names_s4 :
    (k40NoS3S4Fns.map Fn.name).all (fun n => !kissatSearch3Names.contains n) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
