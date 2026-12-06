/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard05: 11727 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_sparse_collect` (7711) + `kissat_scale_delta_probe`
(4016)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard9Args : List Nat :=
  [6584]

@[expose] def shard9Rets : List Nat := [0]

@[expose] def shard9In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero (.node .zero .zero .zero .zero (.leaf 116) .zero .zero .zero) .zero) .zero .zero
  .zero (.node .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero
  (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 72) (.leaf 109)
  (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728)
  (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) .zero .zero .zero (.leaf 994) .zero
  .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336)
  .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576)
  (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf
  8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128)
  (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 60) .zero (.leaf 4294967295) (.leaf 12)
  .zero .zero .zero) (.node .zero (.leaf 2) .zero .zero .zero .zero .zero (.leaf 1000))) (.node
  (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 5)) (.node .zero .zero
  (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero
  (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672)
  (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336))
  (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100)
  .zero) (.node .zero (.leaf 2000) .zero (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero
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
  34359738465) (.leaf 34359738457) (.leaf 8589934629)) (.node (.leaf 8589934601) .zero .zero .zero
  .zero (.leaf 25769803793) (.leaf 25769803825) .zero) (.node .zero .zero .zero (.leaf 34359738425)
  (.leaf 17179869249) .zero .zero .zero) (.node .zero (.leaf 17179869257) .zero (.leaf 4294967296)
  (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 21474836483)) (.node (.leaf 8589934602) (.leaf
  68719476747) (.leaf 73014444036) .zero .zero .zero .zero .zero) .zero .zero) (.node .zero .zero
  (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296)) (.node (.leaf 12884901890)
  (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf 47244640266) .zero .zero .zero)
  (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero .zero) (.node (.leaf
  4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero (.leaf
  4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero .zero (.leaf
  10) .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 8589934592)) (.node
  (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf 47244640259) (.leaf 21474836483)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 21474836482))) (.node (.node (.leaf 8589934592)
  (.leaf 47244640259) (.leaf 17179869186) (.leaf 8589934592) (.leaf 12884901891) (.leaf 42949672976)
  (.leaf 8589934592) (.leaf 47244640259)) (.node (.leaf 73014444035) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 47244640272) (.leaf 8589934592) (.leaf 42949672963) (.leaf 73014444034) (.leaf
  8589934592)) (.node (.leaf 68719476739) (.leaf 21474836502) (.leaf 8589934592) (.leaf 21474836483)
  (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035) (.leaf 17179869206)) (.node (.leaf
  8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf 18446744069414584320) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  77309411327) (.leaf 18446744069414584374)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 77309411327) (.leaf 21474836522) (.leaf 17179869196) (.leaf
  18446744069414584320) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 73014444031) (.leaf 18446744069414584386) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 77309411327) (.leaf 17179869214) (.leaf 21474836498) (.leaf
  18446744069414584326) (.leaf 98784247807) (.leaf 17179869232)) (.node (.leaf 8589934658) (.leaf
  12884901924) (.leaf 21474836504) (.leaf 94489280566) (.leaf 18446744069414584380) (.leaf
  18446744073709551615) (.leaf 77309411327) (.leaf 68719476796)) (.node (.leaf 18446744069414584368)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 47244640255) (.leaf 47244640280)))
  (.node (.node (.leaf 47244640262) (.leaf 42949672990) (.leaf 47244640256) (.leaf 42949672996)
  (.leaf 42949672972) (.leaf 47244640298) (.leaf 18446744069414584338) (.leaf 18446744073709551615))
  (.node (.leaf 4294967295) .zero .zero .zero .zero .zero .zero .zero) .zero .zero (.node (.leaf
  12884901904) (.leaf 8589934616) (.leaf 77309411339) (.leaf 42949672976) (.leaf 73014444056) (.leaf
  128849018891) .zero .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero .zero .zero
  .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387)
  (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf
  2321078057832165408) (.leaf 3251654099987341369) (.leaf 3605747366619848758) (.leaf
  734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf 3616707405480668426) (.leaf
  4119984638284935200) (.leaf 3677804960540601632) (.leaf 3467826899650686240) (.leaf
  3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard9Out : WSlab :=
(shard9In.patchWords [(317, 48), (369, 72), (372, 8), (374, 2), (583, 4294967333), (584,
  4294967305), (595, 21474836537), (596, 4294967361), (601, 73), (615, 18446744073709551615), (616,
  18446744073709551615), (617, 18446744073709551615), (618, 18446744073709551615), (619,
  18446744073709551615), (620, 18446744073709551615), (621, 18446744073709551615), (622,
  18446744073709551615), (623, 18446744073709551615), (624, 18446744073709551615), (625,
  18446744073709551615), (626, 18446744073709551615), (784, 17179869187), (785, 21474836496), (918,
  9223372114164187135), (919, 18446744073709551615), (922, 17179869183), (923, 8589934592), (924,
  8589934604), (925, 18446744069414584362), (932, 9223372109869219839), (933, 18446744073709551615),
  (938, 17179869183), (939, 8589934598), (940, 12884901906), (941, 18446744069414584350), (942,
  9223372058329612287), (943, 103079215107), (944, 154618822658), (945, 18446744073709551615), (946,
  9223372062624579583), (947, 18446744073709551615), (948, 18446744073709551615), (950,
  18446744073709551615), (951, 18446744073709551615), (952, 18446744073709551615), (959,
  47244640256), (960, 68719476742), (961, 47244640280), (962, 42949672990), (963, 47244640268),
  (964, 68719476754), (965, 42949672996), (966, 18446744069414584362)])

@[expose] def shard9Memo : UCallMemo :=
  { fnId := 149, args := shard9Args, memIn := shard9In,
    rets := shard9Rets, memOut := shard9Out }

private theorem shard9_eval :
    interpUMemo 4 bvCdclUTbl [] 227 []
      (pushListRev shard9Args []) uf_149 shard9In =
      some (shard9Rets, shard9Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_sparse_collect` (shard 9, `7711` IR steps). -/
theorem shard9_run :
    USlabRun kbRawMod "kissat_sparse_collect" [i64] [i64]
      shard9Args shard9In shard9Rets shard9Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [])
    (fnId := 149) ?_ rfl rfl shard9_eval
  intro _ h; cases h

@[expose] def shard10Args : List Nat :=
  [6584, 100]

@[expose] def shard10Rets : List Nat := [8657]

@[expose] def shard10In : WSlab :=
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
  .zero) (.node .zero (.leaf 2000) .zero (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero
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

@[expose] def shard10Out : WSlab :=
  (shard10In.patchWords [])

@[expose] def shard10Memo : UCallMemo :=
  { fnId := 28, args := shard10Args, memIn := shard10In,
    rets := shard10Rets, memOut := shard10Out }

private theorem shard10_eval :
    interpUMemo 4 bvCdclUTbl [] 146 []
      (pushListRev shard10Args []) Kissat.NvCdcl.uf_28 shard10In =
      some (shard10Rets, shard10Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_scale_delta_probe` (shard 10, `4016` IR steps). -/
theorem shard10_run :
    USlabRun kbRawMod "kissat_scale_delta_probe" [i64, i64] [i64]
      shard10Args shard10In shard10Rets shard10Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [])
    (fnId := 28) ?_ rfl rfl shard10_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
