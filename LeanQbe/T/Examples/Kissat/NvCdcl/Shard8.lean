/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard3
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard4
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard7
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 8: `kissat_preprocess` (`12133` IR steps)

Kernel-checked `USlabRun` shard (fuel `257`, deps `[3, 4, 7]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] noncomputable def shard8Args : List Nat :=
  [6488]

@[expose] noncomputable def shard8Rets : List Nat := [1]

@[expose] noncomputable def shard8In : WSlab :=
shard1Out

@[expose] noncomputable def shard8Out : WSlab :=
shard7Out

@[expose] noncomputable def shard8Memo : UCallMemo :=
  { fnId := 413, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 3 cdclUTbl [shard3Memo, shard4Memo, shard7Memo] 257 []
      (pushListRev shard8Args []) uf_413 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 8, `12133` IR steps). -/
theorem shard8_run :
    USlabRun kissatModule "kissat_preprocess" [i64] [i64]
      shard8Args shard8In shard8Rets shard8Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard3Memo, shard4Memo, shard7Memo]) (fnId := 413)
    ?_ rfl rfl shard8_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard3_run
  · cases hsig; exact shard4_run
  · cases hsig; exact shard7_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
