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
# Kissat DIMACS Clause Parse Shards 5–9 (`kissat_parse_clause`) (`Cec.NvTier2.Shard05`)

Kernel-checked `USlabRun` shards 5–9 (`kissat_parse_clause`, `1,251–1,396` steps each, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section
/-- Checkpointed shard 5: `kissat_parse_clause` (fn 123, 1295 total steps). -/
@[expose] def shard5Args : List Nat :=
  [9264, 5209]
@[expose] def shard5Rets : List Nat := [1]
@[expose] def shard5In : WSlab :=
  shard4Out.patchWords [(743, 0)]
@[expose] def shard5Out : WSlab :=
  shard5In.patchWords [(648, 5057), (649, 0), (653, 3), (709, 1), (722, 0), (723, 1), (724, 1),
  (725, 2), (726, 2), (743, 2), (745, 2), (760, 2), (1084, 8766028253177), (1614, 8589934593),
  (2144, 4294967295), (2250, 18446744069414584321), (2356, 8589934593), (2568,
  18446744069414584320), (2571, 18446744069414584321), (2675, 4294967297), (2676, 4294967298),
  (4363, 4602678819172646912), (5011, 8589934592), (29397, 9223372045444710400), (29398,
  2147483649)]
@[expose] def shard5Memo : UCallMemo :=
  { fnId := 123, args := shard5Args, memIn := shard5In,
    rets := shard5Rets, memOut := shard5Out }

private theorem shard5_eval :
    interpUMemo 4 cecTier2UTbl [] 44 [] (pushListRev shard5Args []) Kissat.NvCdcl.uf_123
    shard5In = some (shard5Rets, shard5Out) := by
  t_kernel_rfl

theorem shard5_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard5Args shard5In shard5Rets shard5Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard5_eval
  intro _ h; cases h

/-- Checkpointed shard 6: `kissat_parse_clause` (fn 123, 1365 total steps). -/
@[expose] def shard6Args : List Nat :=
  [9264, 5209]
@[expose] def shard6Rets : List Nat := [1]
@[expose] def shard6In : WSlab :=
  shard5Out
@[expose] def shard6Out : WSlab :=
  shard6In.patchWords [(648, 5065), (653, 6), (704, 1), (709, 2), (723, 2), (724, 2), (725, 3),
  (726, 3), (743, 3), (745, 3), (760, 3), (1085, 2041), (1614, 21474836481), (2145,
  18446744069414584321), (2250, 8589934593), (2357, 3), (2571, 8589934593), (2675, 8589934595),
  (2679, 4294967301), (4364, 4604180019048437078), (5011, 12884901888), (29397,
  18446744069414584320), (29398, 9223372047592194049), (29399, 9223372043297226757)]
@[expose] def shard6Memo : UCallMemo :=
  { fnId := 123, args := shard6Args, memIn := shard6In,
    rets := shard6Rets, memOut := shard6Out }

private theorem shard6_eval :
    interpUMemo 4 cecTier2UTbl [] 47 [] (pushListRev shard6Args []) Kissat.NvCdcl.uf_123
    shard6In = some (shard6Rets, shard6Out) := by
  t_kernel_rfl

theorem shard6_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard6Args shard6In shard6Rets shard6Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard6_eval
  intro _ h; cases h

/-- Checkpointed shard 7: `kissat_parse_clause` (fn 123, 1286 total steps). -/
@[expose] def shard7Args : List Nat :=
  [9264, 5209]
@[expose] def shard7Rets : List Nat := [1]
@[expose] def shard7In : WSlab :=
  shard6Out.patchWords [(648, 5074), (652, 6), (653, 10), (707, 1), (1614, 12884901888), (1615,
  4), (2674, 8589934598), (2677, 8589934600), (5036, 8589934592), (5037, 3), (5038,
  17179869187), (29400, 3)]
@[expose] def shard7Out : WSlab :=
  shard7In.patchWords [(648, 5082), (653, 15), (704, 4), (709, 3), (723, 3), (724, 3), (725, 4),
  (726, 4), (743, 4), (745, 4), (760, 4), (1085, 8766028253177), (1614, 12884901895), (2145,
  8589934593), (2251, 18446744069414584323), (2357, 17179869187), (2568, 12884901888), (2677,
  12884901899), (2681, 4294967306), (4365, 4604930618986332160), (5011, 17179869184), (29401,
  18446744073709551615), (29402, 2147483651), (29403, 9223372066919546880), (29404, 4294967295)]
@[expose] def shard7Memo : UCallMemo :=
  { fnId := 123, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 4 cecTier2UTbl [] 49 [] (pushListRev shard7Args []) Kissat.NvCdcl.uf_123
    shard7In = some (shard7Rets, shard7Out) := by
  t_kernel_rfl

theorem shard7_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard7Args shard7In shard7Rets shard7Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard7_eval
  intro _ h; cases h

/-- Checkpointed shard 8: `kissat_parse_clause` (fn 123, 1396 total steps). -/
@[expose] def shard8Args : List Nat :=
  [9264, 5209]
@[expose] def shard8Rets : List Nat := [1]
@[expose] def shard8In : WSlab :=
  shard7Out.patchWords [(648, 5098), (652, 12), (653, 23), (704, 6), (707, 2), (709, 4), (1614,
  8589934598), (1615, 5), (2676, 12884901908), (2678, 4294967313), (2680, 8589934610), (2681,
  8589934607), (5039, 8589934592), (5040, 25769803779), (5041, 21474836482), (29398,
  9223372049739677695), (29402, 4294967295), (29404, 9223372054034644991), (29405,
  9223372069067030532), (29406, 25769803778), (29407, 27917287425), (29408, 6)]
@[expose] def shard8Out : WSlab :=
  shard8In.patchWords [(648, 5106), (653, 28), (704, 9), (709, 5), (723, 4), (724, 4), (725, 5),
  (726, 5), (743, 5), (745, 5), (760, 5), (1086, 2041), (1614, 4294967305), (2146,
  18446744069414584323), (2251, 17179869187), (2358, 5), (2569, 18446744069414584324), (2675,
  12884901912), (2683, 4294967319), (4366, 4605380978949069210), (5011, 21474836480), (29398,
  18446744073709551615), (29399, 9223372045444710399), (29408, 9223372041149743110), (29409,
  9223372060477095938), (29410, 18446744071562067977)]
@[expose] def shard8Memo : UCallMemo :=
  { fnId := 123, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 4 cecTier2UTbl [] 49 [] (pushListRev shard8Args []) Kissat.NvCdcl.uf_123
    shard8In = some (shard8Rets, shard8Out) := by
  t_kernel_rfl

theorem shard8_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard8Args shard8In shard8Rets shard8Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard8_eval
  intro _ h; cases h

/-- Checkpointed shard 9: `kissat_parse_clause` (fn 123, 1251 total steps). -/
@[expose] def shard9Args : List Nat :=
  [9264, 5209]
@[expose] def shard9Rets : List Nat := [1]
@[expose] def shard9In : WSlab :=
  shard8Out.patchWords [(648, 5122), (652, 18), (653, 36), (704, 11), (707, 3), (709, 6), (1614,
  8), (1615, 6), (2674, 17179869190), (2681, 12884901918), (2682, 8589934626), (2683,
  8589934620), (5042, 8589934592), (5043, 34359738371), (5044, 25769803776), (29401,
  51539607560), (29404, 18446744073709551615), (29405, 9223372071214514175), (29408,
  18446744069414584326), (29411, 9223372069067030529), (29412, 9223372056182128643), (29413,
  18446744071562067977), (29414, 51539607552)]
@[expose] def shard9Out : WSlab :=
  shard9In.patchWords [(648, 5130), (653, 37), (704, 10), (709, 7), (723, 5), (724, 5), (725,
  6), (726, 6), (743, 6), (745, 6), (760, 6), (1086, 8766028253177), (1614, 12884901899), (2146,
  17179869187), (2252, 18446744069414584325), (2358, 25769803781), (2569, 21474836484), (2677,
  17179869195), (2685, 4294967332), (4367, 4605681218924227243), (5011, 25769803776), (29404,
  18446744071562067979), (29415, 2147483651)]
@[expose] def shard9Memo : UCallMemo :=
  { fnId := 123, args := shard9Args, memIn := shard9In,
    rets := shard9Rets, memOut := shard9Out }

private theorem shard9_eval :
    interpUMemo 4 cecTier2UTbl [] 42 [] (pushListRev shard9Args []) Kissat.NvCdcl.uf_123
    shard9In = some (shard9Rets, shard9Out) := by
  t_kernel_rfl

theorem shard9_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard9Args shard9In shard9Rets shard9Out := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := []) (fnId := 123) ?_ rfl rfl
    shard9_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Cec.NvTier2
