/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard03
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard02
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard04: 21387 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_lucky` (14272) + `kissat_sparse_collect` (7115)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] noncomputable def shard7Args : List Nat :=
  [6584]

@[expose] noncomputable def shard7Rets : List Nat := [0]

@[expose] noncomputable def shard7In : WSlab :=
shard3Out

@[expose] noncomputable def shard7Out : WSlab :=
  (shard7In.patchWords [(52, 116), (318, 109), (332, 994), (333, 0), (369, 60), (377, 2), (495,
  21474836496), (496, 8589934603), (502, 12884901888), (503, 1), (504, 8589934592), (566, 2), (572,
  73014444031), (573, 18446744069414584331), (581, 34359738465), (582, 34359738457), (583,
  8589934629), (584, 8589934601), (589, 25769803793), (590, 25769803825), (595, 34359738425), (596,
  17179869249), (601, 17179869257), (663, 4294967296), (664, 12884901890), (665, 21474836484),
  (666, 30064771078), (667, 38654705672), (668, 47244640266), (760, 42949672963), (761,
  17179869187), (763, 47244640259), (764, 21474836483), (766, 42949672963), (767, 21474836482),
  (769, 47244640259), (770, 17179869186), (773, 42949672976), (775, 47244640259), (776,
  73014444035), (779, 47244640272), (781, 42949672963), (782, 73014444034), (784, 68719476739),
  (785, 21474836502), (790, 73014444035), (791, 17179869206), (914, 18446744069414584320), (915,
  18446744073709551615), (916, 18446744073709551615), (917, 18446744073709551615), (918,
  77309411327), (919, 18446744069414584374), (920, 18446744073709551615), (921,
  18446744073709551615), (922, 77309411327), (923, 21474836522), (924, 17179869196), (925,
  18446744069414584320), (926, 18446744073709551615), (927, 18446744073709551615), (928,
  18446744073709551615), (929, 18446744073709551615), (930, 18446744073709551615), (931,
  18446744073709551615), (932, 73014444031), (933, 18446744069414584386), (934,
  18446744073709551615), (935, 18446744073709551615), (936, 18446744073709551615), (937,
  18446744073709551615), (938, 77309411327), (939, 17179869214), (940, 21474836498), (941,
  18446744069414584326), (942, 98784247807), (943, 17179869232), (944, 8589934658), (945,
  12884901924), (946, 21474836504), (947, 94489280566), (948, 18446744069414584380), (949,
  18446744073709551615), (950, 77309411327), (951, 68719476796), (952, 18446744069414584368), (953,
  18446744073709551615), (954, 18446744073709551615), (955, 18446744073709551615), (956,
  18446744073709551615), (957, 18446744073709551615), (958, 47244640255), (959, 47244640280), (960,
  47244640262), (961, 42949672990), (962, 47244640256), (963, 42949672996), (964, 42949672972),
  (965, 47244640298), (966, 18446744069414584338), (967, 18446744073709551615), (968, 4294967295),
  (992, 12884901904), (993, 8589934616), (994, 77309411339), (995, 42949672976), (996,
  73014444056), (997, 128849018891)])

@[expose] noncomputable def shard7Memo : UCallMemo :=
  { fnId := 206, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 3 bvCdclUTbl [shard6Memo] 247 []
      (pushListRev shard7Args []) Kissat.NvCdcl.uf_206 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 7, `14272` IR steps). -/
theorem shard7_run :
    USlabRun kbRawMod "kissat_lucky" [i64] [i64]
      shard7Args shard7In shard7Rets shard7Out :=
  USlabRun.of_interpUMemo_singleton bvCdclUTbl_compiles (e := shard6Memo)
    rfl shard6_run (fnId := 206) (by t_kernel_rfl) (by t_kernel_rfl)
    shard7_eval

@[expose] noncomputable def shard8Args : List Nat :=
  [6584]

@[expose] noncomputable def shard8Rets : List Nat := [0]

@[expose] noncomputable def shard8In : WSlab :=
shard7Out

@[expose] noncomputable def shard8Out : WSlab :=
  (shard8In.patchWords [(317, 48), (369, 72), (372, 8), (374, 2), (583, 4294967333), (584,
  4294967305), (595, 21474836537), (596, 4294967361), (601, 73), (784, 17179869187), (785,
  21474836496), (918, 9223372114164187135), (919, 18446744073709551615), (922, 17179869183), (923,
  8589934592), (924, 8589934604), (925, 18446744069414584362), (932, 9223372109869219839), (933,
  18446744073709551615), (938, 17179869183), (939, 8589934598), (940, 12884901906), (941,
  18446744069414584350), (942, 9223372058329612287), (943, 103079215107), (944, 154618822658),
  (945, 18446744073709551615), (946, 9223372062624579583), (947, 18446744073709551615), (948,
  18446744073709551615), (950, 18446744073709551615), (951, 18446744073709551615), (952,
  18446744073709551615), (959, 47244640256), (960, 68719476742), (961, 47244640280), (962,
  42949672990), (963, 47244640268), (964, 68719476754), (965, 42949672996), (966,
  18446744069414584362)])

@[expose] noncomputable def shard8Memo : UCallMemo :=
  { fnId := 149, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 3 bvCdclUTbl [] 202 []
      (pushListRev shard8Args []) uf_149 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_sparse_collect` (shard 8, `7115` IR steps). -/
theorem shard8_run :
    USlabRun kbRawMod "kissat_sparse_collect" [i64] [i64]
      shard8Args shard8In shard8Rets shard8Out :=
  USlabRun.of_interpUMemo_nil bvCdclUTbl_compiles (fnId := 149)
    (by t_kernel_rfl) (by t_kernel_rfl) shard8_eval

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
