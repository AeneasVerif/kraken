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
# CEC Tier-2 Kissat Checkpointed Shard05
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Checkpointed shard 14: `kissat_parse_clause` (fn 127, 1344 steps). -/
@[expose] def shard14Args : List Nat :=
  [9264, 5209]
@[expose] def shard14Rets : List Nat := [1]
@[expose] def shard14In : WSlab :=
  shard13Out.patchWords
    [(648, 5138), (653, 40), (704, 11), (709, 8), (1614, 21474836491), (2679, 8589934630), (2685,
    8589934628), (29466, 18446744073709551615), (29482, 9223372060477095939), (29483,
    9223372086246899713)]
@[expose] def shard14Out : WSlab :=
  shard13Out.patchWords
    [(648, 5146), (652, 24), (653, 48), (704, 15), (707, 4), (709, 8), (1614, 8589934602), (1615,
    4), (2676, 21474836522), (2679, 8589934630), (2684, 8589934632), (2685, 8589934628), (5151,
    8589934592), (5152, 42949672963), (5153, 17179869186), (29466, 18446744073709551615), (29474,
    18446744073709551615), (29475, 18446744073709551615), (29482, 9223372060477095939), (29483,
    9223372086246899713), (29484, 77309411330), (29485, 27917287425), (29486, 42949672966),
    (29487, 18446744069414584338)]
@[expose] def shard14Memo : UCallMemo :=
  { fnId := 127, args := shard14Args, memIn := shard14In,
    rets := shard14Rets, memOut := shard14Out }

private theorem shard14_eval :
    interpUMemo 4 cecTier2UTbl [] 62 []
      (pushListRev shard14Args []) uf_127 shard14In =
      some (shard14Rets, shard14Out) := by
  t_kernel_rfl

theorem shard14_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard14Args shard14In shard14Rets shard14Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard14_eval

/-- Checkpointed shard 15: `kissat_parse_clause` (fn 127, 1368 steps). -/
@[expose] def shard15Args : List Nat :=
  [9264, 5209]
@[expose] def shard15Rets : List Nat := [1]
@[expose] def shard15In : WSlab :=
  shard14Out
@[expose] def shard15Out : WSlab :=
  shard14Out.patchWords
    [(648, 5153), (653, 49), (704, 14), (709, 9), (723, 6), (724, 6), (725, 7), (726, 7), (743,
    7), (745, 7), (760, 7), (1087, 1145), (1614, 8589934605), (2147, 18446744069414584325), (2252,
    25769803781), (2359, 7), (2570, 18446744069414584326), (2676, 25769803818), (2687,
    4294967344), (4368, 4605895676049340124), (5008, 14), (5011, 30064771072), (29487,
    9223372092689350674), (29488, 2147483650)]
@[expose] def shard15Memo : UCallMemo :=
  { fnId := 127, args := shard15Args, memIn := shard15In,
    rets := shard15Rets, memOut := shard15Out }

private theorem shard15_eval :
    interpUMemo 4 cecTier2UTbl [] 42 []
      (pushListRev shard15Args []) uf_127 shard15In =
      some (shard15Rets, shard15Out) := by
  t_kernel_rfl

theorem shard15_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard15Args shard15In shard15Rets shard15Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard15_eval

/-- Checkpointed shard 16: `kissat_parse_clause` (fn 127, 1192 steps). -/
@[expose] def shard16Args : List Nat :=
  [9264, 5209]
@[expose] def shard16Rets : List Nat := [1]
@[expose] def shard16In : WSlab :=
  shard15Out.patchWords
    [(648, 5160), (653, 52), (704, 15), (709, 10), (1614, 17179869197), (2678, 8589934642), (2687,
    8589934640), (29472, 18446744073709551615), (29488, 9223372056182128642), (29489,
    9223372094836834311)]
@[expose] def shard16Out : WSlab :=
  shard15Out.patchWords
    [(648, 5170), (652, 30), (653, 54), (704, 13), (707, 5), (709, 10), (1614, 12884901900),
    (1615, 5), (2677, 25769803787), (2678, 8589934642), (2686, 8589934644), (2687, 8589934640),
    (5154, 8589934592), (5155, 51539607555), (5156, 21474836483), (29471, 53687091211), (29472,
    18446744069414584344), (29488, 9223372056182128642), (29489, 9223372094836834311), (29490,
    103079215107)]
@[expose] def shard16Memo : UCallMemo :=
  { fnId := 127, args := shard16Args, memIn := shard16In,
    rets := shard16Rets, memOut := shard16Out }

private theorem shard16_eval :
    interpUMemo 4 cecTier2UTbl [] 46 []
      (pushListRev shard16Args []) uf_127 shard16In =
      some (shard16Rets, shard16Out) := by
  t_kernel_rfl

theorem shard16_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard16Args shard16In shard16Rets shard16Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard16_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
