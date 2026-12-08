/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
import LeanQbe.T.FlatLemmas

/-!
# Kissat40 No-Search3 Call Check Shard `1` (`Backtrack..Parse`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public def k40NoS3S1Fns : List Fn :=
  Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ Internal.fns ++
    PropSearch.fns ++ Parse.fns

public theorem k40_noSearch3_s1 :
    (k40NoS3S1Fns.all fun fn =>
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem k40_disj_s1 :
    (k40NoS3S1Fns.map Fn.name).all (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by
  t_kernel_rfl

public theorem k40_noS3Names_s1 :
    (k40NoS3S1Fns.map Fn.name).all (fun n => !kissatSearch3Names.contains n) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
