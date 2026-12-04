/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Input
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard6
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard8
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 9: `kissat_solve_bytes_seeded` (`15579` IR steps)

Kernel-checked `USlabRun` shard (fuel `292`, deps `[6, 8]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard9Args : List Nat :=
  [4096, 86, 4182, 6144, 1024, 0]

@[expose] def shard9Rets : List Nat := [20]

@[expose] def shard9In : WSlab := cdclInitSlab

@[expose] def shard9Out : WSlab := shard8Out

@[expose] def shard9Memo : UCallMemo :=
  { fnId := 419, args := shard9Args, memIn := shard9In,
    rets := shard9Rets, memOut := shard9Out }

private theorem shard9_eval :
    interpUMemo 3 cdclUTbl [shard6Memo, shard8Memo] 292 []
      (pushListRev shard9Args []) uf_419 shard9In =
      some (shard9Rets, shard9Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes_seeded` (shard 9, `15579` IR steps). -/
theorem shard9_run :
    USlabRun kissatModule "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard9Args shard9In shard9Rets shard9Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard6Memo, shard8Memo]) (fnId := 419)
    ?_ rfl rfl shard9_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hsig; exact shard6_run
  · cases hsig; exact shard8_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
