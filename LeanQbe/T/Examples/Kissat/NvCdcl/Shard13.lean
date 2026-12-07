/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Input
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard9
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard12
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 13: `kissat_solve_bytes_seeded` (`4029` IR steps)

Kernel-checked `USlabRun` shard (fuel `307`, deps `[1, 9, 12]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard13Args : List Nat :=
  [4096, 86, 4182, 6144, 1024, 0]

@[expose] def shard13Rets : List Nat := [20]

@[expose] def shard13In : WSlab :=
cdclInitSlab

@[expose] def shard13Out : WSlab :=
shard12Out

@[expose] def shard13Memo : UCallMemo :=
  { fnId := 416, args := shard13Args, memIn := shard13In,
    rets := shard13Rets, memOut := shard13Out }

private theorem shard13_eval :
    interpUMemo 3 cdclUTbl [shard1Memo, shard9Memo, shard12Memo] 307 []
      (pushListRev shard13Args []) uf_416 shard13In =
      some (shard13Rets, shard13Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes_seeded` (shard 13, `4029` IR steps). -/
theorem shard13_run :
    USlabRun kissatModule "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard13Args shard13In shard13Rets shard13Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard1Memo, shard9Memo, shard12Memo]) (fnId := 416)
    ?_ rfl rfl shard13_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard1_run
  · cases hsig; exact shard9_run
  · cases hsig; exact shard12_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
