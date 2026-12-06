/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard04: 19019 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_lucky_scan` (4875) + `kissat_lucky` (14144)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard7Args : List Nat :=
  [6584, 0, 1]

@[expose] def shard7Rets : List Nat := [0]

@[expose] def shard7In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf
  310) (.leaf 156) (.leaf 72) (.leaf 49) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944)
  (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf
  8168) .zero .zero .zero (.leaf 1024) (.leaf 4294967295) .zero .zero) (.node (.leaf 8224) (.leaf
  8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336) .zero (.leaf 4607182418800017408))
  (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1))
  (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf
  7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128) (.leaf 9792) (.leaf 52) (.leaf 8))
  (.node .zero .zero .zero (.leaf 4294967295) (.leaf 12) .zero .zero .zero) (.node (.leaf 1) .zero
  .zero .zero .zero .zero .zero (.leaf 1000))) (.node (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf
  8) (.leaf 8) (.leaf 4) (.leaf 5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf
  2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf
  4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784)
  (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304)
  (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero
  (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 2000) .zero
  (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero (.node .zero (.leaf
  18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf
  16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf
  4917737553920) (.leaf 1145) (.leaf 4917737553920) .zero (.leaf 1145) (.leaf 4913442586624)) .zero
  (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero
  (.leaf 22)) (.node .zero (.leaf 11) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node .zero
  .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615)
  .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero
  .zero .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744069414584321) (.leaf
  12884901887) (.leaf 18446744073709551615) (.leaf 18446744069414584325) (.leaf
  18446744073709551615) (.leaf 17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325)
  (.leaf 38654705663) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero (.leaf 4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf
  4) (.leaf 21474836480) .zero .zero .zero .zero) (.node .zero .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 4294967295) .zero .zero (.leaf 34359738389) (.leaf 34359738369) (.leaf 34359738405)) (.node
  (.leaf 34359738377) .zero .zero .zero .zero (.leaf 17179869201) (.leaf 17179869213) .zero) (.node
  .zero .zero .zero (.leaf 17179869217) (.leaf 17179869229) .zero .zero .zero) (.node .zero .zero
  .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf
  73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830) (.leaf 21474836483))
  (.node (.leaf 8589934602) (.leaf 68719476747) (.leaf 73014444036) .zero .zero .zero .zero .zero)
  .zero .zero) (.node .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero (.leaf
  4602678819172646912) .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf
  4604930618986332160) .zero .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero
  .zero (.node .zero .zero .zero .zero (.leaf 10) .zero .zero (.leaf 21474836480)) .zero .zero
  (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 8589934592)) (.node (.leaf 12884901891) (.leaf 42949672964) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 47244640261) (.leaf 8589934592) (.leaf 8589934595) (.leaf 42949672965)))
  (.node (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640260) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 68719476746) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf
  73014444043) (.leaf 8589934592) (.leaf 8589934595) (.leaf 68719476747) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 73014444042) (.leaf 8589934592)) (.node (.leaf 21474836483) (.leaf 94489280528)
  (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf 17179869187)
  (.leaf 94489280529)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf
  17179869184) (.leaf 21474836480) (.leaf 42949672966) (.leaf 47244640280) (.leaf 12884901918)
  (.leaf 8589934598)) (.node (.leaf 68719476748) (.leaf 73014444080) (.leaf 12884901942) (.leaf
  8589934616) (.leaf 21474836522) (.leaf 17179869196) (.leaf 47244640274) (.leaf 42949672996))
  (.node (.leaf 12884901930) (.leaf 8589934622) (.leaf 21474836516) (.leaf 17179869232) (.leaf
  12884901954) (.leaf 8589934592) (.leaf 73014444050) (.leaf 68719476796)) (.node (.leaf
  21474836546) (.leaf 17179869238) (.leaf 73014444092) (.leaf 68719476796) (.leaf 21474836546)
  (.leaf 17179869238) (.leaf 60) .zero) .zero .zero) .zero) (.node (.node (.node .zero .zero .zero
  .zero .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf
  3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf
  3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] def shard7Out : WSlab :=
(shard7In.patchWords [(52, 32), (318, 77), (332, 1016), (333, 36), (369, 28), (377, 2), (495,
  17179869187), (496, 73014444042), (503, 1), (504, 8589934592), (506, 3), (566, 1), (572,
  17179869183), (573, 18446744069414584324), (581, 21), (583, 25769803813), (584, 25769803785),
  (589, 25769803793), (590, 25769803825), (595, 25769803833), (596, 25769803841), (601,
  17179869257), (663, 4294967296), (664, 12884901890), (665, 21474836484), (666, 30064771078), (667,
  38654705672), (668, 47244640266), (766, 21474836483), (767, 8589934602), (769, 17179869187), (770,
  8589934603), (778, 47244640259), (779, 8589934608), (781, 42949672963), (782, 8589934609), (784,
  68719476739), (785, 21474836502), (790, 73014444035), (791, 17179869206), (920, 73014444044),
  (921, 18446744069414584374), (922, 17179869183), (925, 18446744069414584332), (926,
  18446744073709551615), (927, 18446744073709551615), (928, 18446744073709551615), (929,
  18446744073709551615), (930, 18446744073709551615), (931, 18446744073709551615), (932,
  17179869183), (934, 68719476754), (935, 18446744069414584386), (936, 18446744073709551615), (937,
  18446744073709551615), (938, 17179869183), (939, 8589934622), (940, 17179869220), (941,
  18446744069414584338), (942, 25769803775), (943, 17179869232), (944, 47244640322), (945,
  18446744069414584356), (946, 25769803775), (947, 17179869238), (948, 42949673020), (949,
  18446744069414584362), (950, 77309411327), (951, 68719476796), (952, 48), (992, 68719476758),
  (993, 47244640304), (994, 77309411332), (995, 47244640272), (996, 73014444068), (997,
  180388626442)])

@[expose] def shard7Memo : UCallMemo :=
  { fnId := 206, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 4 bvCdclUTbl [] 92 []
      (pushListRev shard7Args []) Kissat.NvCdcl.uf_206 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky_scan` (shard 7, `4875` IR steps). -/
theorem shard7_run :
    USlabRun kbRawMod "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard7Args shard7In shard7Rets shard7Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [])
    (fnId := 206) ?_ rfl rfl shard7_eval
  intro _ h; cases h

@[expose] def shard8Args : List Nat :=
  [6584]

@[expose] def shard8Rets : List Nat := [0]

@[expose] def shard8In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf
  310) (.leaf 156) (.leaf 72) (.leaf 49) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944)
  (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf
  8168) .zero .zero .zero (.leaf 1024) (.leaf 4294967295) .zero .zero) (.node (.leaf 8224) (.leaf
  8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336) .zero (.leaf 4607182418800017408))
  (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1))
  (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf
  7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128) (.leaf 9792) (.leaf 52) (.leaf 8))
  (.node .zero .zero .zero (.leaf 4294967295) (.leaf 12) .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 1000))) (.node (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8)
  (.leaf 8) (.leaf 4) (.leaf 5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2)
  (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf
  4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784)
  (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304)
  (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero
  (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 2000) .zero
  (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero (.node .zero (.leaf
  18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf
  16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf
  4917737553920) (.leaf 1145) (.leaf 4917737553920) .zero (.leaf 1145) (.leaf 4913442586624)) .zero
  (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero
  (.leaf 22)) (.node .zero (.leaf 11) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node .zero
  .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615)
  .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero
  .zero .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744069414584321) (.leaf
  12884901887) (.leaf 18446744073709551615) (.leaf 18446744069414584325) (.leaf
  18446744073709551615) (.leaf 17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325)
  (.leaf 38654705663) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero (.leaf 4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf
  4) (.leaf 21474836480) .zero .zero .zero .zero) (.node .zero .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 4294967295) .zero .zero (.leaf 34359738389) (.leaf 34359738369) (.leaf 34359738405)) (.node
  (.leaf 34359738377) .zero .zero .zero .zero (.leaf 17179869201) (.leaf 17179869213) .zero) (.node
  .zero .zero .zero (.leaf 17179869217) (.leaf 17179869229) .zero .zero .zero) (.node .zero .zero
  .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf
  73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830) (.leaf 21474836483))
  (.node (.leaf 8589934602) (.leaf 68719476747) (.leaf 73014444036) .zero .zero .zero .zero .zero)
  .zero .zero) (.node .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero (.leaf
  4602678819172646912) .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf
  4604930618986332160) .zero .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero
  .zero (.node .zero .zero .zero .zero (.leaf 10) .zero .zero (.leaf 21474836480)) .zero .zero
  (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 8589934592)) (.node (.leaf 12884901891) (.leaf 42949672964) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 47244640261) (.leaf 8589934592) (.leaf 8589934595) (.leaf 42949672965)))
  (.node (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640260) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 68719476746) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf
  73014444043) (.leaf 8589934592) (.leaf 8589934595) (.leaf 68719476747) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 73014444042) (.leaf 8589934592)) (.node (.leaf 21474836483) (.leaf 94489280528)
  (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf 17179869187)
  (.leaf 94489280529)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf
  17179869184) (.leaf 21474836480) (.leaf 42949672966) (.leaf 47244640280) (.leaf 12884901918)
  (.leaf 8589934598)) (.node (.leaf 68719476748) (.leaf 73014444080) (.leaf 12884901942) (.leaf
  8589934616) (.leaf 21474836522) (.leaf 17179869196) (.leaf 47244640274) (.leaf 42949672996))
  (.node (.leaf 12884901930) (.leaf 8589934622) (.leaf 21474836516) (.leaf 17179869232) (.leaf
  12884901954) (.leaf 8589934592) (.leaf 73014444050) (.leaf 68719476796)) (.node (.leaf
  21474836546) (.leaf 17179869238) (.leaf 73014444092) (.leaf 68719476796) (.leaf 21474836546)
  (.leaf 17179869238) (.leaf 60) .zero) .zero .zero) .zero) (.node (.node (.node .zero .zero .zero
  .zero .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf
  3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf
  3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] def shard8Out : WSlab :=
(shard8In.patchWords [(52, 116), (318, 109), (332, 994), (333, 0), (369, 60), (377, 2), (495,
  21474836496), (496, 8589934603), (502, 12884901888), (503, 1), (504, 8589934592), (566, 2), (572,
  73014444031), (573, 18446744069414584331), (581, 34359738465), (582, 34359738457), (583,
  8589934629), (584, 8589934601), (589, 25769803793), (590, 25769803825), (595, 34359738425), (596,
  17179869249), (601, 17179869257), (663, 4294967296), (664, 12884901890), (665, 21474836484), (666,
  30064771078), (667, 38654705672), (668, 47244640266), (760, 42949672963), (761, 17179869187),
  (763, 47244640259), (764, 21474836483), (766, 42949672963), (767, 21474836482), (769,
  47244640259), (770, 17179869186), (773, 42949672976), (775, 47244640259), (776, 73014444035),
  (779, 47244640272), (781, 42949672963), (782, 73014444034), (784, 68719476739), (785,
  21474836502), (790, 73014444035), (791, 17179869206), (914, 18446744069414584320), (915,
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
  (992, 12884901904), (993, 8589934616), (994, 77309411339), (995, 42949672976), (996, 73014444056),
  (997, 128849018891)])

@[expose] def shard8Memo : UCallMemo :=
  { fnId := 208, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 4 bvCdclUTbl [shard7Memo] 247 []
      (pushListRev shard8Args []) Kissat.NvCdcl.uf_208 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 8, `14144` IR steps). -/
theorem shard8_run :
    USlabRun kbRawMod "kissat_lucky" [i64] [i64]
      shard8Args shard8In shard8Rets shard8Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [shard7Memo])
    (fnId := 208) ?_ rfl rfl shard8_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard7_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
