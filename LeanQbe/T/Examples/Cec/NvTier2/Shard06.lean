/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard04
import LeanQbe.T.FlatLemmas

/-!
# Kissat DIMACS Clause Parse Shards 10–13 (`kissat_parse_clause`) (`Cec.NvTier2.Shard06`)

Kernel-checked `USlabRun` shards 10–13 (`kissat_parse_clause`, `1,201–1,287` steps each, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section
/-- Checkpointed shard 10: `kissat_parse_clause` (fn 123, 1233 total steps). -/
@[expose] def shard10Args : List Nat :=
  [9264, 5209]
@[expose] def shard10Rets : List Nat := [1]
@[expose] def shard10In : WSlab :=
  shard4Out.patchWords [(648, 5138), (649, 0), (652, 18), (653, 40), (704, 11), (707, 3), (709,
  8), (722, 0), (723, 5), (724, 5), (725, 6), (726, 6), (743, 6), (745, 6), (760, 6), (1084,
  8766028253177), (1085, 8766028253177), (1086, 8766028253177), (1614, 21474836491), (1615, 6),
  (2144, 4294967295), (2145, 8589934593), (2146, 17179869187), (2250, 8589934593), (2251,
  17179869187), (2252, 18446744069414584325), (2356, 8589934593), (2357, 17179869187), (2358,
  25769803781), (2568, 12884901888), (2569, 21474836484), (2571, 8589934593), (2674,
  17179869190), (2675, 12884901912), (2676, 12884901908), (2677, 17179869195), (2678,
  4294967313), (2679, 8589934630), (2680, 8589934610), (2681, 12884901918), (2682, 8589934626),
  (2683, 8589934620), (2685, 8589934628), (4363, 4602678819172646912), (4364,
  4604180019048437078), (4365, 4604930618986332160), (4366, 4605380978949069210), (4367,
  4605681218924227243), (5011, 25769803776), (5036, 8589934592), (5037, 3), (5038, 17179869187),
  (5039, 8589934592), (5040, 25769803779), (5041, 21474836482), (5042, 8589934592), (5043,
  34359738371), (5044, 25769803776), (29397, 18446744069414584320), (29398,
  18446744073709551615), (29399, 18446744073709551615), (29400, 3), (29401, 51539607560),
  (29402, 4294967295), (29403, 9223372066919546880), (29404, 18446744071562067979), (29405,
  9223372071214514175), (29406, 25769803778), (29407, 27917287425), (29408,
  18446744069414584326), (29409, 9223372060477095938), (29410, 18446744071562067977), (29411,
  9223372069067030529), (29412, 9223372056182128643), (29413, 18446744071562067977), (29414,
  51539607552), (29415, 9223372060477095939), (29416, 9223372086246899713)]
@[expose] def shard10Out : WSlab :=
  shard10In.patchWords [(648, 5146), (652, 24), (653, 48), (704, 15), (707, 4), (1614,
  8589934602), (1615, 4), (2676, 21474836522), (2684, 8589934632), (5045, 8589934592), (5046,
  42949672963), (5047, 17179869186), (29407, 18446744073709551615), (29408,
  18446744073709551615), (29417, 77309411330), (29418, 27917287425), (29419, 42949672966),
  (29420, 18446744069414584338)]
@[expose] def shard10Memo : UCallMemo :=
  { fnId := 123, args := shard10Args, memIn := shard10In,
    rets := shard10Rets, memOut := shard10Out }

private theorem shard10_eval :
    interpUMemo 4 cecTier2UTbl [] 62 [] (pushListRev shard10Args []) Kissat.NvCdcl.uf_123
    shard10In = some (shard10Rets, shard10Out) := by
  t_kernel_rfl

theorem shard10_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard10Args shard10In shard10Rets shard10Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard10_eval
  intro _ h; cases h

/-- Checkpointed shard 11: `kissat_parse_clause` (fn 123, 1254 total steps). -/
@[expose] def shard11Args : List Nat :=
  [9264, 5209]
@[expose] def shard11Rets : List Nat := [1]
@[expose] def shard11In : WSlab :=
  shard10Out
@[expose] def shard11Out : WSlab :=
  shard11In.patchWords [(648, 5153), (653, 49), (704, 14), (709, 9), (723, 6), (724, 6), (725,
  7), (726, 7), (743, 7), (745, 7), (760, 7), (1087, 2041), (1614, 8589934605), (2147,
  18446744069414584325), (2252, 25769803781), (2359, 7), (2570, 18446744069414584326), (2676,
  25769803818), (2687, 4294967344), (4368, 4605895676049340124), (5011, 30064771072), (29420,
  9223372092689350674), (29421, 2147483650)]
@[expose] def shard11Memo : UCallMemo :=
  { fnId := 123, args := shard11Args, memIn := shard11In,
    rets := shard11Rets, memOut := shard11Out }

private theorem shard11_eval :
    interpUMemo 4 cecTier2UTbl [] 42 [] (pushListRev shard11Args []) Kissat.NvCdcl.uf_123
    shard11In = some (shard11Rets, shard11Out) := by
  t_kernel_rfl

theorem shard11_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard11Args shard11In shard11Rets shard11Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard11_eval
  intro _ h; cases h

/-- Checkpointed shard 12: `kissat_parse_clause` (fn 123, 1287 total steps). -/
@[expose] def shard12Args : List Nat :=
  [9264, 5209]
@[expose] def shard12Rets : List Nat := [1]
@[expose] def shard12In : WSlab :=
  shard11Out.patchWords [(648, 5170), (652, 30), (653, 54), (704, 13), (707, 5), (709, 10),
  (1614, 12884901900), (1615, 5), (2677, 25769803787), (2678, 8589934642), (2686, 8589934644),
  (2687, 8589934640), (5048, 8589934592), (5049, 51539607555), (5050, 21474836483), (29404,
  53687091211), (29405, 18446744069414584344), (29421, 9223372056182128642), (29422,
  9223372094836834311), (29423, 103079215107)]
@[expose] def shard12Out : WSlab :=
  shard12In.patchWords [(648, 5178), (653, 59), (704, 16), (709, 11), (723, 7), (724, 7), (725,
  8), (726, 8), (743, 8), (745, 8), (760, 8), (1087, 8766028253177), (1614, 47244640271), (2147,
  25769803781), (2253, 18446744069414584327), (2359, 34359738375), (2570, 30064771078), (2685,
  12884901943), (2689, 4294967350), (4369, 4606056518893174784), (5011, 34359738368), (29415,
  18446744073709551615), (29424, 9223372051887161355), (29425, 9223372103426768901), (29426,
  4294967295)]
@[expose] def shard12Memo : UCallMemo :=
  { fnId := 123, args := shard12Args, memIn := shard12In,
    rets := shard12Rets, memOut := shard12Out }

private theorem shard12_eval :
    interpUMemo 4 cecTier2UTbl [] 49 [] (pushListRev shard12Args []) Kissat.NvCdcl.uf_123
    shard12In = some (shard12Rets, shard12Out) := by
  t_kernel_rfl

theorem shard12_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard12Args shard12In shard12Rets shard12Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard12_eval
  intro _ h; cases h

/-- Checkpointed shard 13: `kissat_parse_clause` (fn 123, 1201 total steps). -/
@[expose] def shard13Args : List Nat :=
  [9264, 5209]
@[expose] def shard13Rets : List Nat := [1]
@[expose] def shard13In : WSlab :=
  shard12Out.patchWords [(648, 5186), (653, 65), (704, 20), (709, 12), (1614, 55834574863),
  (2687, 12884901949), (2689, 8589934651), (29421, 18446744073709551615), (29424,
  9223372054034644991), (29426, 9223372088394383359), (29427, 9223372047592194061), (29428,
  9223372103426768900), (29429, 4294967295)]
@[expose] def shard13Out : WSlab :=
  shard13In.patchWords [(648, 5194), (652, 36), (653, 71), (704, 22), (707, 6), (1614,
  42949672974), (1615, 12), (2684, 17179869251), (2688, 8589934657), (5051, 8589934592), (5052,
  60129542147), (5053, 51539607562), (29417, 18446744073709551615), (29429, 47244640255),
  (29430, 8589934622), (29431, 60129542162), (29432, 30)]
@[expose] def shard13Memo : UCallMemo :=
  { fnId := 123, args := shard13Args, memIn := shard13In,
    rets := shard13Rets, memOut := shard13Out }

private theorem shard13_eval :
    interpUMemo 4 cecTier2UTbl [] 60 [] (pushListRev shard13Args []) Kissat.NvCdcl.uf_123
    shard13In = some (shard13Rets, shard13Out) := by
  t_kernel_rfl

theorem shard13_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard13Args shard13In shard13Rets shard13Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard13_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Cec.NvTier2
