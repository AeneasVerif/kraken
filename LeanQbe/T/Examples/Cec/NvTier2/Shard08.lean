/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard07
public import LeanQbe.T.Examples.Cec.NvTier2.Shard06
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard08
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Checkpointed shard 23: `kissat_lucky_scan` (fn 204, 9910 steps). -/
@[expose] def shard23Args : List Nat :=
  [9264, 1, 1]
@[expose] def shard23Rets : List Nat := [20]
@[expose] def shard23In : WSlab :=
  shard22In.patchWords
    [(387, 37), (653, 81), (664, 0), (665, 0), (666, 0), (667, 99999988), (668, 24), (704, 28),
    (745, 8), (790, 0), (791, 0), (1190, 0), (1191, 0), (1192, 0), (1193, 0), (1296,
    18446744073709551615), (1297, 18446744073709551615), (1298, 18446744073709551615), (1299,
    18446744073709551615), (1402, 30064771073), (1403, 60129542152), (1404, 55834574859), (1405,
    17179869186), (1508, 25769803776), (1509, 4294967303), (1510, 17179869186), (1511,
    12884901893), (2568, 8589934591), (2674, 1), (2678, 25769803841), (2680, 8589934649), (5144,
    4), (5150, 6), (29468, 53687091211), (29492, 38654705663), (29493, 18446744069414584332),
    (29497, 15032385549), (29498, 8589934592), (29499, 18446744069414584338), (29504,
    9223372075509481471), (29505, 4294967295), (29506, 0), (41626, 12884901893), (41627,
    25769803800)]
@[expose] def shard23Out : WSlab :=
  shard22Out.patchWords
    [(387, 116), (653, 89), (664, 8), (665, 7), (667, 99999965), (668, 18), (689, 3), (704, 36),
    (710, 8), (722, 4294967295), (723, 4294967295), (724, 4294967295), (725, 0), (745, 0), (774,
    1), (790, 143835907860922879), (791, 18374970149410176769), (1084, 4913442587768), (1085,
    4913442587768), (1086, 4913442587768), (1087, 4913442587768), (1402, 30064771073), (1403,
    60129542152), (1404, 55834574859), (1405, 21474836483), (1508, 25769803776), (1509,
    4294967303), (1510, 17179869186), (1511, 12884901893), (1614, 34359738371), (2145,
    18446744073709551615), (2146, 18446744073709551615), (2147, 18446744073709551615), (2250,
    18446744073709551615), (2251, 18446744073709551615), (2252, 18446744073709551615), (2253,
    18446744073709551615), (2462, 25769803776), (2568, 12884901887), (2674, 81), (2678,
    25769803841), (2680, 8589934677), (5144, 4), (5150, 6), (29473, 27917287433), (29477,
    17179869190), (29498, 12884901906), (29499, 18446744069414584320), (29501, 15032385547),
    (29502, 8589934616), (29503, 18446744069414584326), (29504, 18446744073709551615), (29505,
    18446744073709551615), (29506, 38654705663), (29507, 18446744069414584332), (29508,
    4294967295), (41626, 8589934597), (41627, 25769803782)]
@[expose] def shard23Memo : UCallMemo :=
  { fnId := 204, args := shard23Args, memIn := shard23In,
    rets := shard23Rets, memOut := shard23Out }

private theorem shard23_eval :
    interpUMemo 4 cecTier2UTbl [shard22Memo] 141 []
      (pushListRev shard23Args []) uf_204 shard23In =
      some (shard23Rets, shard23Out) := by
  t_kernel_rfl

theorem shard23_run :
    USlabRun cecRawMod "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard23Args shard23In shard23Rets shard23Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard22Memo)
    rfl shard22_run (fnId := 204) (by t_kernel_rfl) rfl shard23_eval

/-- Checkpointed shard 24: `kissat_lucky` (fn 206, 7681 steps). -/
@[expose] def shard24Args : List Nat :=
  [9264]
@[expose] def shard24Rets : List Nat := [20]
@[expose] def shard24In : WSlab :=
  shard19Out
@[expose] def shard24Out : WSlab :=
  shard23Out.patchWords
    [(711, 0)]
@[expose] def shard24Memo : UCallMemo :=
  { fnId := 206, args := shard24Args, memIn := shard24In,
    rets := shard24Rets, memOut := shard24Out }

private theorem shard24_eval :
    interpUMemo 4 cecTier2UTbl [shard23Memo] 158 []
      (pushListRev shard24Args []) uf_206 shard24In =
      some (shard24Rets, shard24Out) := by
  t_kernel_rfl

theorem shard24_run :
    USlabRun cecRawMod "kissat_lucky" [i64] [i64]
      shard24Args shard24In shard24Rets shard24Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard23Memo)
    rfl shard23_run (fnId := 206) (by t_kernel_rfl) rfl shard24_eval

/-- Checkpointed shard 25: `kissat_preprocess` (fn 413, 17 steps). -/
@[expose] def shard25Args : List Nat :=
  [9264]
@[expose] def shard25Rets : List Nat := [20]
@[expose] def shard25In : WSlab :=
  shard19Out
@[expose] def shard25Out : WSlab :=
  shard24Out
@[expose] def shard25Memo : UCallMemo :=
  { fnId := 413, args := shard25Args, memIn := shard25In,
    rets := shard25Rets, memOut := shard25Out }

private theorem shard25_eval :
    interpUMemo 4 cecTier2UTbl [shard24Memo] 159 []
      (pushListRev shard25Args []) uf_413 shard25In =
      some (shard25Rets, shard25Out) := by
  t_kernel_rfl

theorem shard25_run :
    USlabRun cecRawMod "kissat_preprocess" [i64] [i64]
      shard25Args shard25In shard25Rets shard25Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard24Memo)
    rfl shard24_run (fnId := 413) (by t_kernel_rfl) rfl shard25_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
