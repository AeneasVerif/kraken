/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard03
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard04
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Checkpointed shard 10: `kissat_parse_clause` (fn 127, 1400 steps). -/
@[expose] def shard10Args : List Nat :=
  [9264, 5209]
@[expose] def shard10Rets : List Nat := [1]
@[expose] def shard10In : WSlab :=
  shard9Out
@[expose] def shard10Out : WSlab :=
  shard9Out.patchWords
    [(648, 5082), (653, 15), (704, 4), (709, 3), (723, 3), (724, 3), (725, 4), (726, 4), (743, 4),
    (745, 4), (760, 4), (1085, 4917737555065), (1614, 12884901895), (2145, 8589934593), (2251,
    18446744069414584323), (2357, 17179869187), (2568, 12884901888), (2677, 12884901899), (2681,
    4294967306), (4365, 4604930618986332160), (5008, 8), (5011, 17179869184), (29468,
    18446744073709551615), (29469, 2147483651), (29470, 9223372066919546880), (29471, 4294967295)]
@[expose] def shard10Memo : UCallMemo :=
  { fnId := 127, args := shard10Args, memIn := shard10In,
    rets := shard10Rets, memOut := shard10Out }

private theorem shard10_eval :
    interpUMemo 4 cecTier2UTbl [] 49 []
      (pushListRev shard10Args []) uf_127 shard10In =
      some (shard10Rets, shard10Out) := by
  t_kernel_rfl

theorem shard10_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard10Args shard10In shard10Rets shard10Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard10_eval

/-- Checkpointed shard 11: `kissat_parse_clause` (fn 127, 1299 steps). -/
@[expose] def shard11Args : List Nat :=
  [9264, 5209]
@[expose] def shard11Rets : List Nat := [1]
@[expose] def shard11In : WSlab :=
  shard10Out.patchWords
    [(648, 5089), (653, 18), (704, 5), (709, 4), (1614, 17179869191), (2678, 4294967313), (2681,
    8589934607), (29469, 4294967295), (29471, 9223372054034644991), (29472, 9223372069067030532)]
@[expose] def shard11Out : WSlab :=
  shard10Out.patchWords
    [(648, 5098), (652, 12), (653, 23), (704, 6), (707, 2), (709, 4), (1614, 8589934598), (1615,
    5), (2676, 12884901908), (2678, 4294967313), (2680, 8589934610), (2681, 8589934607), (5145,
    8589934592), (5146, 25769803779), (5147, 21474836482), (29465, 9223372049739677695), (29469,
    4294967295), (29471, 9223372054034644991), (29472, 9223372069067030532), (29473, 25769803778),
    (29474, 27917287425), (29475, 6)]
@[expose] def shard11Memo : UCallMemo :=
  { fnId := 127, args := shard11Args, memIn := shard11In,
    rets := shard11Rets, memOut := shard11Out }

private theorem shard11_eval :
    interpUMemo 4 cecTier2UTbl [] 59 []
      (pushListRev shard11Args []) uf_127 shard11In =
      some (shard11Rets, shard11Out) := by
  t_kernel_rfl

theorem shard11_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard11Args shard11In shard11Rets shard11Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard11_eval

/-- Checkpointed shard 12: `kissat_parse_clause` (fn 127, 1510 steps). -/
@[expose] def shard12Args : List Nat :=
  [9264, 5209]
@[expose] def shard12Rets : List Nat := [1]
@[expose] def shard12In : WSlab :=
  shard11Out
@[expose] def shard12Out : WSlab :=
  shard11Out.patchWords
    [(648, 5106), (653, 28), (704, 9), (709, 5), (723, 4), (724, 4), (725, 5), (726, 5), (743, 5),
    (745, 5), (760, 5), (1086, 1145), (1614, 4294967305), (2146, 18446744069414584323), (2251,
    17179869187), (2358, 5), (2569, 18446744069414584324), (2675, 12884901912), (2683,
    4294967319), (4366, 4605380978949069210), (5008, 10), (5011, 21474836480), (29465,
    18446744073709551615), (29466, 9223372045444710399), (29475, 9223372041149743110), (29476,
    9223372060477095938), (29477, 18446744071562067977)]
@[expose] def shard12Memo : UCallMemo :=
  { fnId := 127, args := shard12Args, memIn := shard12In,
    rets := shard12Rets, memOut := shard12Out }

private theorem shard12_eval :
    interpUMemo 4 cecTier2UTbl [] 49 []
      (pushListRev shard12Args []) uf_127 shard12In =
      some (shard12Rets, shard12Out) := by
  t_kernel_rfl

theorem shard12_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard12Args shard12In shard12Rets shard12Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard12_eval

/-- Checkpointed shard 13: `kissat_parse_clause` (fn 127, 1365 steps). -/
@[expose] def shard13Args : List Nat :=
  [9264, 5209]
@[expose] def shard13Rets : List Nat := [1]
@[expose] def shard13In : WSlab :=
  shard12Out.patchWords
    [(648, 5122), (652, 18), (653, 36), (704, 11), (707, 3), (709, 6), (1614, 8), (1615, 6),
    (2674, 17179869190), (2681, 12884901918), (2682, 8589934626), (2683, 8589934620), (5148,
    8589934592), (5149, 34359738371), (5150, 25769803776), (29468, 51539607560), (29471,
    18446744073709551615), (29472, 9223372071214514175), (29475, 18446744069414584326), (29478,
    9223372069067030529), (29479, 9223372056182128643), (29480, 18446744071562067977), (29481,
    51539607552)]
@[expose] def shard13Out : WSlab :=
  shard12Out.patchWords
    [(648, 5130), (652, 18), (653, 37), (704, 10), (707, 3), (709, 7), (723, 5), (724, 5), (725,
    6), (726, 6), (743, 6), (745, 6), (760, 6), (1086, 4917737555065), (1614, 12884901899), (1615,
    6), (2146, 17179869187), (2252, 18446744069414584325), (2358, 25769803781), (2569,
    21474836484), (2674, 17179869190), (2677, 17179869195), (2681, 12884901918), (2682,
    8589934626), (2683, 8589934620), (2685, 4294967332), (4367, 4605681218924227243), (5008, 12),
    (5011, 25769803776), (5148, 8589934592), (5149, 34359738371), (5150, 25769803776), (29468,
    51539607560), (29471, 18446744071562067979), (29472, 9223372071214514175), (29475,
    18446744069414584326), (29478, 9223372069067030529), (29479, 9223372056182128643), (29480,
    18446744071562067977), (29481, 51539607552), (29482, 2147483651)]
@[expose] def shard13Memo : UCallMemo :=
  { fnId := 127, args := shard13Args, memIn := shard13In,
    rets := shard13Rets, memOut := shard13Out }

private theorem shard13_eval :
    interpUMemo 4 cecTier2UTbl [] 42 []
      (pushListRev shard13Args []) uf_127 shard13In =
      some (shard13Rets, shard13Out) := by
  t_kernel_rfl

theorem shard13_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard13Args shard13In shard13Rets shard13Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard13_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
