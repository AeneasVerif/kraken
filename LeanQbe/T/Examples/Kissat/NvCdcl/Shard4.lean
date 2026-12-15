/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard3
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 4: `kissat_scale_delta_probe` (`3982` IR steps)

Kernel-checked `USlabRun` shard (fuel `144`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] noncomputable def shard4Args : List Nat :=
  [6488, 100]

@[expose] noncomputable def shard4Rets : List Nat := [8810]

@[expose] noncomputable def shard4In : WSlab :=
shard3Out

@[expose] noncomputable def shard4Out : WSlab :=
shard4In

@[expose] noncomputable def shard4Memo : UCallMemo :=
  { fnId := 28, args := shard4Args, memIn := shard4In,
    rets := shard4Rets, memOut := shard4Out }

private theorem shard4_eval :
    interpUMemo 3 cdclUTbl [] 144 []
      (pushListRev shard4Args []) uf_28 shard4In =
      some (shard4Rets, shard4Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_scale_delta_probe` (shard 4, `3982` IR steps). -/
theorem shard4_run :
    USlabRun kissatModule "kissat_scale_delta_probe" [i64, i64] [i64]
      shard4Args shard4In shard4Rets shard4Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 28)
    (fun _ h => by cases h) rfl rfl shard4_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
