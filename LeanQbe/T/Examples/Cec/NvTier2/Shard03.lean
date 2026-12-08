/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Input
public import LeanQbe.T.Examples.Cec.NvTier2.UTbl
public import LeanQbe.T.Examples.Cec.NvTier2.Shard02
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat Checkpointed Shard03
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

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
      (pushListRev shard6Args []) uf_115 shard6In =
      some (shard6Rets, shard6Out) := by
  t_kernel_rfl

theorem shard6_run :
    USlabRun cecRawMod "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      shard6Args shard6In shard6Rets shard6Out :=
  USlabRun.of_interpUMemo_singleton cecTier2UTbl_compiles (e := shard5Memo)
    rfl shard5_run (fnId := 115) (by t_kernel_rfl) rfl shard6_eval

/-- Checkpointed shard 7: `kissat_parse_clause` (fn 127, 1469 steps). -/
@[expose] def shard7Args : List Nat :=
  [9264, 5209]
@[expose] def shard7Rets : List Nat := [1]
@[expose] def shard7In : WSlab :=
  shard3Out.patchWords
    [(743, 0)]
@[expose] def shard7Out : WSlab :=
  shard3Out.patchWords
    [(648, 5057), (649, 0), (653, 3), (709, 1), (722, 0), (723, 1), (724, 1), (725, 2), (726, 2),
    (743, 2), (745, 2), (760, 2), (1084, 4642859648121), (1614, 8589934593), (2144, 4294967295),
    (2250, 18446744069414584321), (2356, 8589934593), (2568, 18446744069414584320), (2571,
    18446744069414584321), (2675, 4294967297), (2676, 4294967298), (4363, 4602678819172646912),
    (5008, 3), (5011, 8589934592), (29464, 9223372045444710400), (29465, 2147483649)]
@[expose] def shard7Memo : UCallMemo :=
  { fnId := 127, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 4 cecTier2UTbl [] 44 []
      (pushListRev shard7Args []) uf_127 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

theorem shard7_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard7Args shard7In shard7Rets shard7Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard7_eval

/-- Checkpointed shard 8: `kissat_parse_clause` (fn 127, 1479 steps). -/
@[expose] def shard8Args : List Nat :=
  [9264, 5209]
@[expose] def shard8Rets : List Nat := [1]
@[expose] def shard8In : WSlab :=
  shard7Out
@[expose] def shard8Out : WSlab :=
  shard7Out.patchWords
    [(648, 5065), (653, 6), (704, 1), (709, 2), (723, 2), (724, 2), (725, 3), (726, 3), (743, 3),
    (745, 3), (760, 3), (1085, 1145), (1614, 21474836481), (2145, 18446744069414584321), (2250,
    8589934593), (2357, 3), (2571, 8589934593), (2675, 8589934595), (2679, 4294967301), (4364,
    4604180019048437078), (5008, 5), (5011, 12884901888), (29464, 18446744069414584320), (29465,
    9223372047592194049), (29466, 9223372043297226757)]
@[expose] def shard8Memo : UCallMemo :=
  { fnId := 127, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 4 cecTier2UTbl [] 47 []
      (pushListRev shard8Args []) uf_127 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

theorem shard8_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard8Args shard8In shard8Rets shard8Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard8_eval

/-- Checkpointed shard 9: `kissat_parse_clause` (fn 127, 1207 steps). -/
@[expose] def shard9Args : List Nat :=
  [9264, 5209]
@[expose] def shard9Rets : List Nat := [1]
@[expose] def shard9In : WSlab :=
  shard8Out
@[expose] def shard9Out : WSlab :=
  shard8Out.patchWords
    [(648, 5074), (652, 6), (653, 10), (707, 1), (1084, 4917737555065), (1614, 12884901888),
    (1615, 4), (2674, 8589934598), (2677, 8589934600), (5008, 6), (5142, 8589934592), (5143, 3),
    (5144, 17179869187), (29467, 3)]
@[expose] def shard9Memo : UCallMemo :=
  { fnId := 127, args := shard9Args, memIn := shard9In,
    rets := shard9Rets, memOut := shard9Out }

private theorem shard9_eval :
    interpUMemo 4 cecTier2UTbl [] 45 []
      (pushListRev shard9Args []) uf_127 shard9In =
      some (shard9Rets, shard9Out) := by
  t_kernel_rfl

theorem shard9_run :
    USlabRun cecRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard9Args shard9In shard9Rets shard9Out :=
  USlabRun.of_interpUMemo_nil cecTier2UTbl_compiles (fnId := 127)
    (by t_kernel_rfl) rfl shard9_eval

end

end LeanQbe.T.Examples.Cec.NvTier2
