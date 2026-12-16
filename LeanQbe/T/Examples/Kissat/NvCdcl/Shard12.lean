/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Input
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard8
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard11
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 12: `kissat_solve_bytes_seeded` (`4029` IR steps)

Kernel-checked `USlabRun` shard (fuel `307`, deps `[1, 8, 11]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] noncomputable def shard12Args : List Nat :=
  [4096, 86, 4182, 6144, 1024, 0]

@[expose] noncomputable def shard12Rets : List Nat := [20]

@[expose] noncomputable def shard12In : WSlab :=
cdclInitSlab

@[expose] noncomputable def shard12Out : WSlab :=
shard11Out

@[expose] noncomputable def shard12Memo : UCallMemo :=
  { fnId := 416, args := shard12Args, memIn := shard12In,
    rets := shard12Rets, memOut := shard12Out }

private theorem shard12_eval :
    interpUMemo 3 cdclUTbl [shard1Memo, shard8Memo, shard11Memo] 307 []
      (pushListRev shard12Args []) uf_416 shard12In =
      some (shard12Rets, shard12Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes_seeded` (shard 12, `4029` IR steps). -/
theorem shard12_run :
    USlabRun kissatModule "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard12Args shard12In shard12Rets shard12Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard1Memo, shard8Memo, shard11Memo]) (fnId := 416)
    ?_ rfl rfl shard12_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard1_run
  · cases hsig; exact shard8_run
  · cases hsig; exact shard11_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
