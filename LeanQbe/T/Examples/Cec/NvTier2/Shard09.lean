/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard03
public import LeanQbe.T.Examples.Cec.NvTier2.Shard07
public import LeanQbe.T.Examples.Cec.NvTier2.Shard08
public import LeanQbe.T.Examples.Cec.NvTier2.Shard02
public import LeanQbe.T.Examples.Cec.NvTier2.Shard01
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard09
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Checkpointed shard 26: `kissat_solve_bytes_seeded` (fn 416, 37 steps). -/
@[expose] def shard26Args : List Nat :=
  [5040, 169, 6960, 557296, 100000000, 0]
@[expose] def shard26Rets : List Nat := [20]
@[expose] def shard26In : WSlab :=
  shard4In
@[expose] def shard26Out : WSlab :=
  shard24Out
@[expose] def shard26Memo : UCallMemo :=
  { fnId := 416, args := shard26Args, memIn := shard26In,
    rets := shard26Rets, memOut := shard26Out }

private theorem shard26_eval :
    interpUMemo 4 cecTier2UTbl [shard6Memo, shard21Memo, shard25Memo] 939 []
      (pushListRev shard26Args []) uf_416 shard26In =
      some (shard26Rets, shard26Out) := by
  t_kernel_rfl

theorem shard26_run :
    USlabRun cecRawMod "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard26Args shard26In shard26Rets shard26Out :=
by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles
    (cache := [shard6Memo, shard21Memo, shard25Memo])
    (fnId := 416) ?_ (by t_kernel_rfl) rfl shard26_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [show cecSigs[shard6Memo.fnId]? = some
      ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard6_run
  · rw [show cecSigs[shard21Memo.fnId]? = some
      ("kissat_parse_dimacs_body", [i64, i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard21_run
  · rw [show cecSigs[shard25Memo.fnId]? = some
      ("kissat_preprocess", [i64], [i64]) by t_kernel_rfl] at hsig
    cases hsig; exact shard25_run

/-- Checkpointed shard 27: `kissat_solve_bytes` (fn 417, 3 steps). -/
@[expose] def shard27Args : List Nat :=
  [5040, 169, 6960, 557296, 100000000]
@[expose] def shard27Rets : List Nat := [20]
@[expose] def shard27In : WSlab :=
  shard4In
@[expose] def shard27Out : WSlab :=
  shard24Out
@[expose] def shard27Memo : UCallMemo :=
  { fnId := 417, args := shard27Args, memIn := shard27In,
    rets := shard27Rets, memOut := shard27Out }

private theorem shard27_eval :
    interpUMemo 4 cecTier2UTbl [shard26Memo] 940 []
      (pushListRev shard27Args []) uf_417 shard27In =
      some (shard27Rets, shard27Out) := by
  t_kernel_rfl

theorem shard27_run :
    USlabRun cecRawMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      shard27Args shard27In shard27Rets shard27Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard26Memo)
    rfl shard26_run (fnId := 417) (by t_kernel_rfl) rfl shard27_eval

/-- Checkpointed shard 28: `cec_cone_refute_kissat` (fn 499, 6852 steps). -/
@[expose] def shard28Args : List Nat :=
  [4256, 16, 11, 6, 8]
@[expose] def shard28Rets : List Nat := [1]
@[expose] def shard28In : WSlab :=
  shard1Out
@[expose] def shard28Out : WSlab :=
  shard24Out.patchWords
    [(48, 3023656976385), (118, 2319670907383259248), (119, 2321359528513899056), (387, 0), (646,
    1), (647, 0), (648, 5049), (650, 44492), (651, 22248), (652, 0), (653, 1), (655, 10440), (656,
    10488), (657, 10496), (658, 10504), (659, 10600), (660, 11024), (661, 188992), (662, 277984),
    (663, 10520), (664, 0), (665, 0), (667, 1000000), (668, 4294967295), (670, 0), (671, 10528),
    (672, 10536), (673, 10664), (674, 10448), (675, 10680), (676, 10544), (679, 2), (689, 0),
    (691, 10512), (692, 10560), (693, 10568), (694, 10576), (695, 10456), (696, 10464), (697,
    10624), (698, 10552), (699, 327136), (700, 10696), (701, 7416), (702, 4096), (704, 0), (707,
    0), (709, 0), (710, 0), (712, 0), (726, 0), (742, 1), (743, 1), (744, 0), (746, 10480), (747,
    10432), (748, 10616), (749, 10672), (750, 10584), (751, 10592), (752, 10632), (753, 10640),
    (754, 10648), (755, 10656), (756, 10424), (757, 10472), (758, 356800), (759, 17288), (760, 0),
    (761, 425952), (762, 34576), (763, 10952), (764, 11400714819323198487), (774, 0), (775, 0),
    (790, 143835907860922368), (791, 18374970149410111488), (797, 1), (800, 4294967295), (805,
    4294967295), (808, 4294967295), (809, 4294967295), (812, 18446744073709551615), (815,
    4294967296), (857, 18446744073709551615), (858, 18446744073709551615), (859,
    18446744073709551615), (860, 18446744073709551615), (861, 18446744073709551615), (862,
    18446744073709551615), (863, 18446744073709551615), (864, 18446744073709551615)]
@[expose] def shard28Memo : UCallMemo :=
  { fnId := 499, args := shard28Args, memIn := shard28In,
    rets := shard28Rets, memOut := shard28Out }

private theorem shard28_eval :
    interpUMemo 4 cecTier2UTbl [shard27Memo] 941 []
      (pushListRev shard28Args []) uf_499 shard28In =
      some (shard28Rets, shard28Out) := by
  t_kernel_rfl

theorem shard28_run :
    USlabRun cecRawMod "cec_cone_refute_kissat" [i64, i32, i32, i32, i32] [.bool]
      shard28Args shard28In shard28Rets shard28Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard27Memo)
    rfl shard27_run (fnId := 499) (by t_kernel_rfl) rfl shard28_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
