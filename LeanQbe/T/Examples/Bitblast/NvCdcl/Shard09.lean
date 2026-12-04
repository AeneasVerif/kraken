/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard03
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard04
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard05
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard08
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard09: 12178 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_preprocess` (12178) (`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard15Args : List Nat :=
  [6584]

@[expose] def shard15Rets : List Nat := [1]

@[expose] def shard15In : WSlab := shard6In

@[expose] def shard15Out : WSlab := shard14In

@[expose] def shard15Memo : UCallMemo :=
  { fnId := 416, args := shard15Args, memIn := shard15In,
    rets := shard15Rets, memOut := shard15Out }

private theorem shard15_eval :
    interpUMemo 3 bvCdclUTbl [shard6Memo, shard7Memo, shard8Memo, shard13Memo, shard14Memo] 328 []
    (pushListRev shard15Args []) Kissat.NvCdcl.uf_416 shard15In =
      some (shard15Rets, shard15Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 15, `12178` IR steps). -/
theorem shard15_run :
    USlabRun kbRawMod "kissat_preprocess" [i64] [i64]
      shard15Args shard15In shard15Rets shard15Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard6Memo, shard7Memo, shard8Memo, shard13Memo, shard14Memo]) (fnId := 416) ?_ rfl
    rfl shard15_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · cases hsig; exact shard6_run
  · cases hsig; exact shard7_run
  · cases hsig; exact shard8_run
  · cases hsig; exact shard13_run
  · cases hsig; exact shard14_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
