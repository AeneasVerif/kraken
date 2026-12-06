/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard02
public import LeanQbe.T.Examples.Cec.NvTier2.Shard03
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard04: 2952 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_init_state_impl` (871) + `kissat_init_state` (3) +
`kissat_init_workspace` (2078)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Checkpointed shard 4: `kissat_init_state_impl` (fn 113, 871 steps). -/
@[expose] def shard4Args : List Nat :=
  [5040, 5209, 9264, 554992, 100000000]
@[expose] def shard4Rets : List Nat := [1]
@[expose] def shard4In : WSlab :=
shard2In.patchWords [(646, 1), (647, 0), (648, 5049), (649, 0), (650, 44492), (651, 22248), (655,
  10440), (656, 10488), (657, 10496), (658, 10504), (659, 10600), (660, 11024), (661, 188992), (662,
  277984), (663, 10520), (667, 999998), (671, 10528), (672, 10536), (673, 10664), (674, 10448),
  (675, 10680), (676, 10544), (679, 2), (691, 10512), (692, 10560), (693, 10568), (694, 10576),
  (695, 10456), (696, 10464), (697, 10624), (698, 10552), (699, 327136), (700, 10696), (701, 7416),
  (702, 4096), (742, 1), (743, 1), (744, 0), (746, 10480), (747, 10432), (748, 10616), (749, 10672),
  (750, 10584), (751, 10592), (752, 10632), (753, 10640), (754, 10648), (755, 10656), (756, 10424),
  (757, 10472), (758, 356800), (759, 17288), (761, 425952), (762, 34576), (763, 10952), (764,
  11400714819323198487)]
@[expose] def shard4Out : WSlab :=
  shard3Out
@[expose] def shard4Memo : UCallMemo :=
  { fnId := 113, args := shard4Args, memIn := shard4In,
    rets := shard4Rets, memOut := shard4Out }

private theorem shard4_eval :
    interpUMemo 4 cecTier2UTbl [shard2Memo, shard3Memo] 936 []
      (pushListRev shard4Args []) Kissat.NvCdcl.uf_113 shard4In =
      some (shard4Rets, shard4Out) := by
  t_kernel_rfl

theorem shard4_run :
    USlabRun cecRawMod "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool]
      shard4Args shard4In shard4Rets shard4Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard2Memo, shard3Memo])
    (fnId := 113) ?_ (by t_kernel_rfl) rfl shard4_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hsig; exact shard2_run
  · cases hsig; exact shard3_run

/-- Checkpointed shard 5: `kissat_init_state` (fn 114, 3 steps). -/
@[expose] def shard5Args : List Nat :=
  [5040, 5209, 9264, 554992, 100000000]
@[expose] def shard5Rets : List Nat := [1]
@[expose] def shard5In : WSlab :=
  shard4In
@[expose] def shard5Out : WSlab :=
  shard3Out
@[expose] def shard5Memo : UCallMemo :=
  { fnId := 114, args := shard5Args, memIn := shard5In,
    rets := shard5Rets, memOut := shard5Out }

private theorem shard5_eval :
    interpUMemo 4 cecTier2UTbl [shard4Memo] 937 []
      (pushListRev shard5Args []) Kissat.NvCdcl.uf_114 shard5In =
      some (shard5Rets, shard5Out) := by
  t_kernel_rfl

theorem shard5_run :
    USlabRun cecRawMod "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
      shard5Args shard5In shard5Rets shard5Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard4Memo])
    (fnId := 114) ?_ (by t_kernel_rfl) rfl shard5_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard4_run

/-- Checkpointed shard 6: `kissat_init_workspace` (fn 115, 2078 steps). -/
@[expose] def shard6Args : List Nat :=
  [5040, 5209, 6960, 557296, 100000000]
@[expose] def shard6Rets : List Nat := [9264]
@[expose] def shard6In : WSlab :=
  shard4In
@[expose] def shard6Out : WSlab :=
  shard3Out
@[expose] def shard6Memo : UCallMemo :=
  { fnId := 115, args := shard6Args, memIn := shard6In,
    rets := shard6Rets, memOut := shard6Out }

private theorem shard6_eval :
    interpUMemo 4 cecTier2UTbl [shard5Memo] 938 []
      (pushListRev shard6Args []) Kissat.NvCdcl.uf_115 shard6In =
      some (shard6Rets, shard6Out) := by
  t_kernel_rfl

theorem shard6_run :
    USlabRun cecRawMod "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      shard6Args shard6In shard6Rets shard6Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard5Memo])
    (fnId := 115) ?_ (by t_kernel_rfl) rfl shard6_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard5_run

end

end LeanQbe.T.Examples.Cec.NvTier2
