/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard06
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard07
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard04
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard05
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard08: 24661 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_probe` (11397) + `kissat_preprocess` (13264)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard15Args : List Nat :=
  [6584, 1]

@[expose] def shard15Rets : List Nat := [1]

@[expose] def shard15In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero (.node .zero .zero .zero .zero (.leaf 116) .zero .zero .zero) .zero) .zero .zero
  .zero (.node .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero
  (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 109)
  (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728)
  (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) .zero .zero .zero (.leaf 994) .zero
  .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336)
  .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576)
  (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf
  8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128)
  (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 72) .zero (.leaf 4294967295) (.leaf 8)
  .zero (.leaf 2) .zero) (.node .zero (.leaf 2) .zero .zero .zero .zero .zero (.leaf 1000))) (.node
  (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 5)) (.node .zero .zero
  (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero
  (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672)
  (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336))
  (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100)
  .zero) (.node .zero (.leaf 8657) .zero (.leaf 43285) .zero .zero .zero .zero) .zero) (.node .zero
  (.node .zero (.leaf 18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero
  .zero (.leaf 16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf
  17196712193) (.leaf 4917737553920) (.leaf 1145) (.leaf 4917737553920) .zero (.leaf 1145) (.leaf
  4913442586624)) .zero (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero (.leaf 21474836496)) (.node (.leaf 8589934603) (.leaf 11) .zero .zero
  .zero .zero (.leaf 12884901888) (.leaf 1)) (.node (.leaf 8589934592) .zero .zero .zero .zero
  (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node .zero .zero .zero
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero
  .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887)
  (.leaf 18446744073709551615) (.leaf 18446744069414584325) (.leaf 18446744073709551615) (.leaf
  17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero .zero
  (.leaf 2) .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584331)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738465) (.leaf 34359738457) (.leaf 4294967333)) (.node (.leaf 4294967305) .zero .zero .zero
  .zero (.leaf 25769803793) (.leaf 25769803825) .zero) (.node .zero .zero .zero (.leaf 21474836537)
  (.leaf 4294967361) .zero .zero .zero) (.node .zero (.leaf 73) .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 18446744069414584321)
  (.leaf 12884901887) (.leaf 18446744073709551615) (.leaf 18446744069414584323)) (.node (.leaf
  21474836479) .zero .zero .zero .zero .zero .zero (.leaf 8589934593))) (.node (.node (.leaf
  34359738373) (.leaf 11) .zero .zero .zero .zero .zero .zero) .zero (.node .zero .zero .zero .zero
  .zero .zero .zero (.leaf 4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf
  30064771078) (.leaf 38654705672) (.leaf 47244640266) .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero (.leaf 4602678819172646912) .zero .zero) (.node (.leaf 4604180019048437078) .zero
  .zero (.leaf 4604930618986332160) .zero .zero (.leaf 4605380978949069210) .zero) .zero .zero)
  (.node .zero .zero (.node .zero .zero .zero .zero (.leaf 10) .zero .zero (.leaf 21474836480))
  .zero .zero (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node .zero
  .zero .zero .zero .zero .zero .zero (.leaf 8589934592)) (.node (.leaf 42949672963) (.leaf
  17179869187) (.leaf 8589934592) (.leaf 47244640259) (.leaf 21474836483) (.leaf 8589934592) (.leaf
  42949672963) (.leaf 21474836482))) (.node (.node (.leaf 8589934592) (.leaf 47244640259) (.leaf
  17179869186) (.leaf 8589934592) (.leaf 12884901891) (.leaf 42949672976) (.leaf 8589934592) (.leaf
  47244640259)) (.node (.leaf 73014444035) (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640272)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 73014444034) (.leaf 8589934592)) (.node (.leaf
  17179869187) (.leaf 21474836496) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf
  8589934592) (.leaf 73014444035) (.leaf 17179869206)) (.node (.leaf 8589934592) (.leaf 17179869187)
  (.leaf 98784247824) .zero .zero .zero .zero .zero) .zero .zero .zero .zero) .zero (.node .zero
  .zero (.node .zero .zero (.leaf 18446744069414584320) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 9223372114164187135) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  17179869183) (.leaf 8589934592) (.leaf 8589934604) (.leaf 18446744069414584362) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  9223372109869219839) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  17179869183) (.leaf 8589934598) (.leaf 12884901906) (.leaf 18446744069414584350) (.leaf
  9223372058329612287) (.leaf 103079215107)) (.node (.leaf 154618822658) (.leaf
  18446744073709551615) (.leaf 9223372062624579583) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 47244640255) (.leaf 47244640256))) (.node (.node (.leaf 68719476742)
  (.leaf 47244640280) (.leaf 42949672990) (.leaf 47244640268) (.leaf 68719476754) (.leaf
  42949672996) (.leaf 18446744069414584362) (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  .zero .zero .zero .zero .zero .zero .zero) .zero .zero (.node (.leaf 12884901904) (.leaf
  8589934616) (.leaf 77309411339) (.leaf 42949672976) (.leaf 73014444056) (.leaf 128849018891) .zero
  .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf
  3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf
  3467831280516934944) (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf
  2321078057832165408) (.leaf 3251654099987341369) (.leaf 3605747366619848758) (.leaf
  734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf 3616707405480668426) (.leaf
  4119984638284935200) (.leaf 3677804960540601632) (.leaf 3467826899650686240) (.leaf
  3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard15Out : WSlab :=
(shard15In.patchWords [(40, 1), (41, 1), (44, 1), (45, 1), (47, 1), (48, 1125917086711809), (52,
  132), (318, 122), (333, 4294967295), (369, 85), (377, 0), (434, 1), (453, 32), (481, 4294967296),
  (482, 2), (483, 12884901888), (485, 2), (492, 18446744071562067972), (495, 21474836483), (496,
  47244640272), (581, 34359738482), (582, 34359738460), (583, 4294967299), (584, 4294967300), (589,
  25769803862), (590, 25769803882), (595, 21474836524), (596, 4294967297), (601, 0), (615,
  4294967302), (616, 21474836484), (617, 47244640266), (618, 18446744069414584323), (623,
  21474836484), (627, 68719476747), (628, 68719476747), (629, 47244640266), (630, 73014444048),
  (639, 68719476747), (663, 0), (664, 0), (665, 0), (666, 0), (667, 0), (668, 0), (914,
  9223372058329612288), (915, 9223372109869219839), (916, 18446744071562067985), (918,
  18446744073709551615), (922, 18446744073709551615), (923, 18446744073709551615), (924,
  18446744073709551615), (925, 18446744073709551615), (932, 18446744073709551615), (936,
  15032385540), (937, 8589934616), (938, 18446744069414584356), (939, 18446744073709551615), (940,
  18446744073709551615), (941, 18446744073709551615), (942, 18446744073709551615), (943,
  18446744073709551615), (944, 18446744073709551615), (946, 18446744073709551615), (957, 3), (958,
  51539607554), (959, 180388626434), (960, 10), (961, 25769803787), (962, 103079215120), (963,
  128849018891), (964, 18446744073709551615), (965, 18446744073709551615), (966,
  18446744073709551615), (967, 25769803779), (968, 77309411330), (969, 128849018883), (970,
  18446744073709551615), (971, 51539607562), (972, 77309411339), (973, 154618822672), (974,
  180388626442), (975, 18446744073709551615), (976, 4294967295)])

@[expose] def shard15Memo : UCallMemo :=
  { fnId := 434, args := shard15Args, memIn := shard15In,
    rets := shard15Rets, memOut := shard15Out }

private theorem shard15_eval :
    interpUMemo 4 bvCdclUTbl [shard11Memo, shard12Memo, shard13Memo, shard14Memo] 254 []
      (pushListRev shard15Args []) Kissat.NvCdcl.uf_434 shard15In =
      some (shard15Rets, shard15Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_probe` (shard 15, `11397` IR steps). -/
theorem shard15_run :
    USlabRun kbRawMod "kissat_probe" [i64, .bool] [i64]
      shard15Args shard15In shard15Rets shard15Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard11Memo, shard12Memo, shard13Memo, shard14Memo])
    (fnId := 434) ?_ rfl rfl shard15_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · cases hsig; exact shard11_run
  · cases hsig; exact shard12_run
  · cases hsig; exact shard13_run
  · cases hsig; exact shard14_run

@[expose] def shard16Args : List Nat :=
  [6584]

@[expose] def shard16Rets : List Nat := [1]

@[expose] def shard16In : WSlab :=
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

@[expose] def shard16Out : WSlab :=
(shard16In.patchWords [(40, 1), (41, 1), (44, 1), (45, 1), (47, 1), (48, 1125917086711809), (52,
  132), (317, 48), (318, 122), (332, 994), (369, 85), (372, 8), (374, 2), (433, 8657), (434, 1),
  (435, 43285), (453, 32), (481, 4294967296), (482, 2), (483, 12884901888), (485, 2), (492,
  18446744071562067972), (495, 21474836483), (496, 47244640272), (502, 12884901888), (503, 1), (504,
  8589934592), (566, 2), (572, 73014444031), (573, 18446744069414584331), (581, 34359738482), (582,
  34359738460), (583, 4294967299), (584, 4294967300), (589, 25769803862), (590, 25769803882), (595,
  21474836524), (596, 4294967297), (615, 4294967302), (616, 21474836484), (617, 47244640266), (618,
  18446744069414584323), (619, 18446744073709551615), (620, 18446744073709551615), (621,
  18446744073709551615), (622, 18446744073709551615), (623, 21474836484), (624,
  18446744073709551615), (625, 18446744073709551615), (626, 18446744073709551615), (627,
  68719476747), (628, 68719476747), (629, 47244640266), (630, 73014444048), (631,
  18446744069414584323), (632, 21474836479), (639, 68719476747), (640, 34359738373), (641, 11),
  (760, 42949672963), (761, 17179869187), (763, 47244640259), (764, 21474836483), (766,
  42949672963), (767, 21474836482), (769, 47244640259), (770, 17179869186), (773, 42949672976),
  (775, 47244640259), (776, 73014444035), (779, 47244640272), (781, 42949672963), (782,
  73014444034), (784, 17179869187), (785, 21474836496), (790, 73014444035), (791, 17179869206),
  (914, 9223372058329612288), (915, 9223372109869219839), (916, 18446744071562067985), (917,
  18446744073709551615), (918, 18446744073709551615), (919, 18446744073709551615), (920,
  18446744073709551615), (921, 18446744073709551615), (922, 18446744073709551615), (923,
  18446744073709551615), (924, 18446744073709551615), (925, 18446744073709551615), (926,
  18446744073709551615), (927, 18446744073709551615), (928, 18446744073709551615), (929,
  18446744073709551615), (930, 18446744073709551615), (931, 18446744073709551615), (932,
  18446744073709551615), (933, 18446744073709551615), (934, 18446744073709551615), (935,
  18446744073709551615), (936, 15032385540), (937, 8589934616), (938, 18446744069414584356), (939,
  18446744073709551615), (940, 18446744073709551615), (941, 18446744073709551615), (942,
  18446744073709551615), (943, 18446744073709551615), (944, 18446744073709551615), (945,
  18446744073709551615), (946, 18446744073709551615), (947, 18446744073709551615), (948,
  18446744073709551615), (949, 18446744073709551615), (950, 18446744073709551615), (951,
  18446744073709551615), (952, 18446744073709551615), (953, 18446744073709551615), (954,
  18446744073709551615), (955, 18446744073709551615), (956, 18446744073709551615), (957, 3), (958,
  51539607554), (959, 180388626434), (960, 10), (961, 25769803787), (962, 103079215120), (963,
  128849018891), (964, 18446744073709551615), (965, 18446744073709551615), (966,
  18446744073709551615), (967, 25769803779), (968, 77309411330), (969, 128849018883), (970,
  18446744073709551615), (971, 51539607562), (972, 77309411339), (973, 154618822672), (974,
  180388626442), (975, 18446744073709551615), (976, 4294967295), (992, 12884901904), (993,
  8589934616), (994, 77309411339), (995, 42949672976), (996, 73014444056), (997, 128849018891)])

@[expose] def shard16Memo : UCallMemo :=
  { fnId := 449, args := shard16Args, memIn := shard16In,
    rets := shard16Rets, memOut := shard16Out }

private theorem shard16_eval :
    interpUMemo 4 bvCdclUTbl [shard8Memo, shard9Memo, shard10Memo, shard15Memo] 286 []
      (pushListRev shard16Args []) Kissat.NvCdcl.uf_449 shard16In =
      some (shard16Rets, shard16Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 16, `13264` IR steps). -/
theorem shard16_run :
    USlabRun kbRawMod "kissat_preprocess" [i64] [i64]
      shard16Args shard16In shard16Rets shard16Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [shard8Memo, shard9Memo, shard10Memo,
    shard15Memo])
    (fnId := 449) ?_ rfl rfl shard16_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · cases hsig; exact shard8_run
  · cases hsig; exact shard9_run
  · cases hsig; exact shard10_run
  · cases hsig; exact shard15_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
