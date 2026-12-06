/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard04
public import LeanQbe.T.Examples.Cec.NvTier2.Shard08
public import LeanQbe.T.Examples.Cec.NvTier2.Shard09
public import LeanQbe.T.Examples.Cec.NvTier2.Shard01
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard10: 7701 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_solve_bytes_seeded` (37) + `kissat_solve_bytes` (3) +
`cec_cone_refute_kissat` (6852) + `cec_cone_refute` (809)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Checkpointed shard 26: `kissat_solve_bytes_seeded` (fn 452, 37 steps). -/
@[expose] def shard26Args : List Nat :=
  [5040, 169, 6960, 557296, 100000000, 0]
@[expose] def shard26Rets : List Nat := [20]
@[expose] def shard26In : WSlab :=
  shard4In
@[expose] def shard26Out : WSlab :=
  shard24Out
@[expose] def shard26Memo : UCallMemo :=
  { fnId := 452, args := shard26Args, memIn := shard26In,
    rets := shard26Rets, memOut := shard26Out }

private theorem shard26_eval :
    interpUMemo 4 cecTier2UTbl [shard6Memo, shard21Memo, shard25Memo] 939 []
      (pushListRev shard26Args []) Kissat.NvCdcl.uf_452 shard26In =
      some (shard26Rets, shard26Out) := by
  t_kernel_rfl

theorem shard26_run :
    USlabRun cecRawMod "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard26Args shard26In shard26Rets shard26Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard6Memo, shard21Memo,
    shard25Memo])
    (fnId := 452) ?_ (by t_kernel_rfl) rfl shard26_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard6_run
  · cases hsig; exact shard21_run
  · cases hsig; exact shard25_run

/-- Checkpointed shard 27: `kissat_solve_bytes` (fn 453, 3 steps). -/
@[expose] def shard27Args : List Nat :=
  [5040, 169, 6960, 557296, 100000000]
@[expose] def shard27Rets : List Nat := [20]
@[expose] def shard27In : WSlab :=
  shard4In
@[expose] def shard27Out : WSlab :=
  shard24Out
@[expose] def shard27Memo : UCallMemo :=
  { fnId := 453, args := shard27Args, memIn := shard27In,
    rets := shard27Rets, memOut := shard27Out }

private theorem shard27_eval :
    interpUMemo 4 cecTier2UTbl [shard26Memo] 940 []
      (pushListRev shard27Args []) Kissat.NvCdcl.uf_453 shard27In =
      some (shard27Rets, shard27Out) := by
  t_kernel_rfl

theorem shard27_run :
    USlabRun cecRawMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      shard27Args shard27In shard27Rets shard27Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard26Memo])
    (fnId := 453) ?_ (by t_kernel_rfl) rfl shard27_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard26_run

/-- Checkpointed shard 28: `cec_cone_refute_kissat` (fn 535, 6852 steps). -/
@[expose] def shard28Args : List Nat :=
  [4256, 16, 11, 6, 8]
@[expose] def shard28Rets : List Nat := [1]
@[expose] def shard28In : WSlab :=
  shard1Out
@[expose] def shard28Out : WSlab :=
shard24Out.patchWords [(48, 3023656976385), (118, 2319670907383259248), (119, 2321359528513899056),
  (387, 0), (646, 1), (647, 0), (648, 5049), (650, 44492), (651, 22248), (652, 0), (653, 1), (655,
  10440), (656, 10488), (657, 10496), (658, 10504), (659, 10600), (660, 11024), (661, 188992), (662,
  277984), (663, 10520), (664, 0), (665, 0), (667, 1000000), (668, 4294967295), (670, 0), (671,
  10528), (672, 10536), (673, 10664), (674, 10448), (675, 10680), (676, 10544), (679, 2), (689, 0),
  (691, 10512), (692, 10560), (693, 10568), (694, 10576), (695, 10456), (696, 10464), (697, 10624),
  (698, 10552), (699, 327136), (700, 10696), (701, 7416), (702, 4096), (704, 0), (707, 0), (709, 0),
  (710, 0), (712, 0), (726, 0), (742, 1), (743, 1), (744, 0), (746, 10480), (747, 10432), (748,
  10616), (749, 10672), (750, 10584), (751, 10592), (752, 10632), (753, 10640), (754, 10648), (755,
  10656), (756, 10424), (757, 10472), (758, 356800), (759, 17288), (760, 0), (761, 425952), (762,
  34576), (763, 10952), (764, 11400714819323198487), (774, 0), (775, 0), (790, 143835907860922368),
  (791, 18374970149410111488), (797, 1), (800, 4294967295), (805, 4294967295), (808, 4294967295),
  (809, 4294967295), (812, 18446744073709551615), (815, 4294967296), (857, 18446744073709551615),
  (858, 18446744073709551615), (859, 18446744073709551615), (860, 18446744073709551615), (861,
  18446744073709551615), (862, 18446744073709551615), (863, 18446744073709551615), (864,
  18446744073709551615)]
@[expose] def shard28Memo : UCallMemo :=
  { fnId := 535, args := shard28Args, memIn := shard28In,
    rets := shard28Rets, memOut := shard28Out }

private theorem shard28_eval :
    interpUMemo 4 cecTier2UTbl [shard27Memo] 941 []
      (pushListRev shard28Args []) uf_535 shard28In =
      some (shard28Rets, shard28Out) := by
  t_kernel_rfl

theorem shard28_run :
    USlabRun cecRawMod "cec_cone_refute_kissat" [i64, i32, i32, i32, i32] [.bool]
      shard28Args shard28In shard28Rets shard28Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard27Memo])
    (fnId := 535) ?_ (by t_kernel_rfl) rfl shard28_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard27_run

/-- Checkpointed shard 29: `cec_cone_refute` (fn 536, 809 steps). -/
@[expose] def shard29Args : List Nat :=
  [4256, 16, 11, 6, 1]
@[expose] def shard29Rets : List Nat := [1]
@[expose] def shard29In : WSlab :=
shard1In.patchWords [(95, 18446744073709551615), (96, 18446744073709551615), (97,
  18446744073709551615), (98, 18446744073709551615), (99, 18446744073709551615), (102, 0), (103, 0),
  (104, 0), (105, 0)]
@[expose] def shard29Out : WSlab :=
shard28Out.patchWords [(95, 18446744073709551615), (96, 18446744073709551615), (97,
  18446744073709551615), (98, 18446744073709551615), (99, 18446744073709551615)]
@[expose] def shard29Memo : UCallMemo :=
  { fnId := 536, args := shard29Args, memIn := shard29In,
    rets := shard29Rets, memOut := shard29Out }

private theorem shard29_eval :
    interpUMemo 4 cecTier2UTbl [shard1Memo, shard28Memo] 944 []
      (pushListRev shard29Args []) uf_536 shard29In =
      some (shard29Rets, shard29Out) := by
  t_kernel_rfl

theorem shard29_run :
    USlabRun cecRawMod "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool]
      shard29Args shard29In shard29Rets shard29Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard1Memo, shard28Memo])
    (fnId := 536) ?_ (by t_kernel_rfl) rfl shard29_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · rw [show cecSigs[shard1Memo.fnId]? = some ("cec_cone_refute_kitten", [i64, i32, i32, i32, i32,
      i64], [.bool]) by t_kernel_rfl] at hsig; cases hsig; exact shard1_run
  · rw [show cecSigs[shard28Memo.fnId]? = some ("cec_cone_refute_kissat", [i64, i32, i32, i32, i32],
      [.bool]) by t_kernel_rfl] at hsig; cases hsig; exact shard28_run

end

end LeanQbe.T.Examples.Cec.NvTier2
