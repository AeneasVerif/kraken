/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard04
public import LeanQbe.T.Examples.Cec.NvTier2.Shard05
public import LeanQbe.T.Examples.Cec.NvTier2.Shard06
public import LeanQbe.T.Examples.Cec.NvTier2.Shard07
import LeanQbe.T.FlatLemmas

/-!
# Kissat DIMACS Parse Composition Shard (`kissat_parse_dimacs_body`) (`Cec.NvTier2.Shard08`)

Kernel-checked `USlabRun` for `kissat_parse_dimacs_body` (`12,288` steps, `deps = [5..14]`,
`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section
/-- Checkpointed shard 15: `kissat_parse_dimacs_body` (fn 126, 31700 total steps). -/
@[expose] def shard15Args : List Nat :=
  [9264, 5209]
@[expose] def shard15Rets : List Nat := [1]
@[expose] def shard15In : WSlab :=
  shard4Out
@[expose] def shard15Out : WSlab :=
  shard14Out
@[expose] def shard15Memo : UCallMemo :=
  { fnId := 126, args := shard15Args, memIn := shard15In,
    rets := shard15Rets, memOut := shard15Out }

private theorem shard15_eval :
    interpUMemo 4 cecTier2UTbl [shard5Memo, shard6Memo, shard7Memo, shard8Memo, shard9Memo,
    shard10Memo, shard11Memo, shard12Memo, shard13Memo, shard14Memo] 769 [] (pushListRev
    shard15Args []) Kissat.NvCdcl.uf_126 shard15In = some (shard15Rets, shard15Out) := by
  t_kernel_rfl

theorem shard15_run :
    USlabRun cecRawMod "kissat_parse_dimacs_body" [i64, i64] [i64]
      shard15Args shard15In shard15Rets shard15Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard5Memo, shard6Memo,
    shard7Memo, shard8Memo, shard9Memo, shard10Memo, shard11Memo, shard12Memo, shard13Memo,
    shard14Memo]) (fnId := 126) ?_ rfl rfl shard15_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hsig; exact shard5_run
  · cases hsig; exact shard6_run
  · cases hsig; exact shard7_run
  · cases hsig; exact shard8_run
  · cases hsig; exact shard9_run
  · cases hsig; exact shard10_run
  · cases hsig; exact shard11_run
  · cases hsig; exact shard12_run
  · cases hsig; exact shard13_run
  · cases hsig; exact shard14_run

end

end LeanQbe.T.Examples.Cec.NvTier2
