/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard01
public import LeanQbe.T.Examples.Cec.NvTier2.Shard04
public import LeanQbe.T.Examples.Cec.NvTier2.Shard08
public import LeanQbe.T.Examples.Cec.NvTier2.Shard09
import LeanQbe.T.FlatLemmas

/-!
# Tier-2 Kissat Fallback & Cone Refutation Shards (`Cec.NvTier2.Shard10`)

Kernel-checked `USlabRun` shards composing `kissat_solve_bytes` (`rc = 20`),
`cec_cone_refute_kissat` (`true`), and `cec_cone_refute` (`true`, after Kitten timeout `shard1`,
`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section
/-- Checkpointed shard 17: `kissat_solve_bytes` (fn 420, 82742 total steps). -/
@[expose] def shard17Args : List Nat :=
  [5040, 169, 6960, 557296, 100000000]
@[expose] def shard17Rets : List Nat := [20]
@[expose] def shard17In : WSlab :=
  shard4In
@[expose] def shard17Out : WSlab :=
  shard16Out.patchWords [(711, 0)]
@[expose] def shard17Memo : UCallMemo :=
  { fnId := 420, args := shard17Args, memIn := shard17In,
    rets := shard17Rets, memOut := shard17Out }

private theorem shard17_eval :
    interpUMemo 4 cecTier2UTbl [shard4Memo, shard15Memo, shard16Memo] 940 [] (pushListRev
    shard17Args []) Kissat.NvCdcl.uf_420 shard17In = some (shard17Rets, shard17Out) := by
  t_kernel_rfl

theorem shard17_run :
    USlabRun cecRawMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      shard17Args shard17In shard17Rets shard17Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard4Memo, shard15Memo,
    shard16Memo]) (fnId := 420) ?_ rfl rfl shard17_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard4_run
  · cases hsig; exact shard15_run
  · cases hsig; exact shard16_run

/-- Checkpointed shard 18: `cec_cone_refute_kissat` (fn 502, 89592 total steps). -/
@[expose] def shard18Args : List Nat :=
  [4256, 16, 11, 6, 8]
@[expose] def shard18Rets : List Nat := [1]
@[expose] def shard18In : WSlab :=
  shard1Out
@[expose] def shard18Out : WSlab :=
  shard17Out.patchWords [(48, 3023656976385), (118, 2319670907383259248), (119,
  2321359528513899056), (387, 0), (646, 1), (647, 0), (648, 5049), (650, 44494), (651, 22248),
  (652, 0), (653, 1), (655, 10440), (656, 10488), (657, 10496), (658, 10504), (659, 10600),
  (660, 11016), (661, 188992), (662, 277984), (663, 10520), (664, 0), (665, 0), (667, 1000000),
  (668, 4294967295), (670, 0), (671, 10528), (672, 10536), (673, 10664), (674, 10448), (675,
  10680), (676, 10544), (679, 2), (689, 0), (691, 10512), (692, 10560), (693, 10568), (694,
  10576), (695, 10456), (696, 10464), (697, 10624), (698, 10552), (699, 327136), (700, 10696),
  (701, 7416), (702, 4096), (704, 0), (707, 0), (709, 0), (710, 0), (712, 0), (722, 4294967295),
  (723, 4294967295), (724, 4294967295), (725, 0), (726, 0), (742, 1), (743, 1), (744, 0), (746,
  10480), (747, 10432), (748, 10616), (749, 10672), (750, 10584), (751, 10592), (752, 10632),
  (753, 10640), (754, 10648), (755, 10656), (756, 10424), (757, 10472), (758, 356800), (759,
  17288), (760, 0), (761, 425952), (762, 34576), (763, 10952), (764, 11400714819323198487),
  (774, 0), (775, 0), (790, 143835907860922368), (791, 18374970149410111488), (797, 1), (800,
  4294967295), (805, 4294967295), (808, 4294967295), (809, 4294967295), (812,
  18446744073709551615), (815, 4294967296), (857, 18446744073709551615), (858,
  18446744073709551615), (859, 18446744073709551615), (860, 18446744073709551615), (861,
  18446744073709551615), (862, 18446744073709551615), (863, 18446744073709551615), (864,
  18446744073709551615)]
@[expose] def shard18Memo : UCallMemo :=
  { fnId := 502, args := shard18Args, memIn := shard18In,
    rets := shard18Rets, memOut := shard18Out }

private theorem shard18_eval :
    interpUMemo 4 cecTier2UTbl [shard17Memo] 941 [] (pushListRev shard18Args []) uf_502
    shard18In = some (shard18Rets, shard18Out) := by
  t_kernel_rfl

theorem shard18_run :
    USlabRun cecRawMod "cec_cone_refute_kissat" [i64, i32, i32, i32, i32] [.bool]
      shard18Args shard18In shard18Rets shard18Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard17Memo]) (fnId := 502) ?_
    (by t_kernel_rfl) rfl shard18_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard17_run

/-- Checkpointed shard 19: `cec_cone_refute` (fn 503, 97742 total steps). -/
@[expose] def shard19Args : List Nat :=
  [4256, 16, 11, 6, 1]
@[expose] def shard19Rets : List Nat := [1]
@[expose] def shard19In : WSlab :=
  shard1In.patchWords [(95, 18446744073709551615), (96, 18446744073709551615), (97,
  18446744073709551615), (98, 18446744073709551615), (99, 18446744073709551615), (102, 0), (103,
  0), (104, 0), (105, 0)]
@[expose] def shard19Out : WSlab :=
  shard18Out.patchWords [(95, 18446744073709551615), (96, 18446744073709551615), (97,
  18446744073709551615), (98, 18446744073709551615), (99, 18446744073709551615)]
@[expose] def shard19Memo : UCallMemo :=
  { fnId := 503, args := shard19Args, memIn := shard19In,
    rets := shard19Rets, memOut := shard19Out }

private theorem shard19_eval :
    interpUMemo 4 cecTier2UTbl [shard1Memo, shard18Memo] 944 [] (pushListRev shard19Args [])
    uf_503 shard19In = some (shard19Rets, shard19Out) := by
  t_kernel_rfl

theorem shard19_run :
    USlabRun cecRawMod "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool]
      shard19Args shard19In shard19Rets shard19Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard1Memo, shard18Memo])
    (fnId := 503) ?_ (by t_kernel_rfl) rfl shard19_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · rw [show cecSigs[shard1Memo.fnId]? = some ("cec_cone_refute_kitten",
      [i64, i32, i32, i32, i32, i64], [.bool]) by t_kernel_rfl] at hsig
    cases hsig; exact shard1_run
  · rw [show cecSigs[shard18Memo.fnId]? = some ("cec_cone_refute_kissat",
      [i64, i32, i32, i32, i32], [.bool]) by t_kernel_rfl] at hsig
    cases hsig; exact shard18_run

end

end LeanQbe.T.Examples.Cec.NvTier2
