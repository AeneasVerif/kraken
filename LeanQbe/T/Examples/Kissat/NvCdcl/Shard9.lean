/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard3
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard4
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard8
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 9: `kissat_preprocess` (`12133` IR steps)

Kernel-checked `USlabRun` shard (fuel `257`, deps `[3, 4, 8]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard9Args : List Nat :=
  [6488]

@[expose] def shard9Rets : List Nat := [1]

@[expose] def shard9In : WSlab :=
shard1Out

@[expose] def shard9Out : WSlab :=
shard8Out

@[expose] def shard9Memo : UCallMemo :=
  { fnId := 413, args := shard9Args, memIn := shard9In,
    rets := shard9Rets, memOut := shard9Out }

private theorem shard9_eval :
    interpUMemo 3 cdclUTbl [shard3Memo, shard4Memo, shard8Memo] 257 []
      (pushListRev shard9Args []) uf_413 shard9In =
      some (shard9Rets, shard9Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 9, `12133` IR steps). -/
theorem shard9_run :
    USlabRun kissatModule "kissat_preprocess" [i64] [i64]
      shard9Args shard9In shard9Rets shard9Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard3Memo, shard4Memo, shard8Memo]) (fnId := 413)
    ?_ rfl rfl shard9_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard3_run
  · cases hsig; exact shard4_run
  · cases hsig; exact shard8_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
