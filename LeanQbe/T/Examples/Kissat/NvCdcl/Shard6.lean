/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard2
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard5
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 6: `kissat_preprocess` (`12165` IR steps)

Kernel-checked `USlabRun` shard (fuel `147`, deps `[1, 2, 5]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard6Args : List Nat :=
  [6488]

@[expose] def shard6Rets : List Nat := [1]

@[expose] def shard6In : WSlab := shard1In

@[expose] def shard6Out : WSlab := shard5Out

@[expose] def shard6Memo : UCallMemo :=
  { fnId := 416, args := shard6Args, memIn := shard6In,
    rets := shard6Rets, memOut := shard6Out }

private theorem shard6_eval :
    interpUMemo 3 cdclUTbl [shard1Memo, shard2Memo, shard5Memo] 147 []
      (pushListRev shard6Args []) uf_416 shard6In =
      some (shard6Rets, shard6Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 6, `12165` IR steps). -/
theorem shard6_run :
    USlabRun kissatModule "kissat_preprocess" [i64] [i64]
      shard6Args shard6In shard6Rets shard6Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard1Memo, shard2Memo, shard5Memo]) (fnId := 416)
    ?_ rfl rfl shard6_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard1_run
  · cases hsig; exact shard2_run
  · cases hsig; exact shard5_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
