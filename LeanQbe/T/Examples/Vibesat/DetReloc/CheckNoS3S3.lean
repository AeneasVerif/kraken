/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Src.Dense
import LeanQbe.T.FlatLemmas

/-!
# Kissat40 No-Search3 Call Check Shard `3` (`Extend..Dense`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public def k40NoS3S3Fns : List Fn :=
  Extend.fns ++ Lucky.fns ++ Vivify.fns ++ Backbone.fns ++ Transitive.fns ++
    Substitute.fns ++ Dense.fns

public theorem k40_noSearch3_s3 :
    (k40NoS3S3Fns.all fun fn =>
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem k40_disj_s3 :
    (k40NoS3S3Fns.map Fn.name).all (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by
  t_kernel_rfl

public theorem k40_noS3Names_s3 :
    (k40NoS3S3Fns.map Fn.name).all (fun n => !kissatSearch3Names.contains n) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
