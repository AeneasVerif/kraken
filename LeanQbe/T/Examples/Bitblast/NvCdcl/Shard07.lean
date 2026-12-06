/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard07: 16931 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_resume_sparse_nosort` (6361) + `kissat_substitute`
(10570)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard13Args : List Nat :=
  [6584]

@[expose] def shard13Rets : List Nat := [1]

@[expose] def shard13In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf
  17179869184) .zero .zero .zero (.leaf 132) .zero .zero .zero) .zero) .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12))
  (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 125) (.leaf
  7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf
  10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) .zero .zero .zero (.leaf 994) (.leaf
  4294967295) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688)
  (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf
  8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf
  12128) (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 72) .zero (.leaf 4294967295) (.leaf
  8) .zero (.leaf 2) .zero) (.node (.leaf 1) .zero .zero .zero .zero .zero .zero (.leaf 1000)))
  (.node (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 5)) (.node
  .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1)
  .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node
  (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616))
  (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872)
  (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) (.leaf 11400714819323198488)
  (.leaf 100) .zero) (.node .zero (.leaf 8657) (.leaf 1) (.leaf 43285) .zero .zero (.leaf 1) .zero)
  .zero) (.node (.node .zero .zero .zero .zero .zero (.leaf 199985) .zero .zero) (.node .zero (.leaf
  18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf
  16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf
  4917737553920) (.leaf 1145) (.leaf 4917737553920) .zero (.leaf 1145) (.leaf 4913442586624)) (.node
  .zero (.leaf 4294967296) (.leaf 2) (.leaf 12884901888) .zero (.leaf 2) .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744071562067972) (.leaf 18446744073709551615) .zero (.leaf
  21474836483)) (.node (.leaf 47244640272) (.leaf 11) .zero .zero .zero .zero (.leaf 12884901888)
  (.leaf 1)) (.node (.leaf 8589934592) .zero .zero .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf
  34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887) (.leaf
  18446744073709551615) (.leaf 18446744069414584325) (.leaf 18446744073709551615) (.leaf
  17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero .zero
  (.leaf 2) .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584331)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738485) (.leaf 34359738473) (.leaf 21474836544)) (.node (.leaf 21474836555) .zero .zero .zero
  .zero (.leaf 34359738457) (.leaf 34359738465) .zero) (.node .zero .zero .zero (.leaf 21474836534)
  (.leaf 21474836484) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 17179869189)) (.node (.leaf 73014444048) (.leaf
  47244640266) (.leaf 18446744069414584323) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  21474836484)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 21474836483) (.leaf 68719476747) (.leaf 47244640266) (.leaf
  73014444048) (.leaf 18446744069414584323)) (.node (.leaf 21474836479) .zero .zero .zero .zero
  .zero .zero (.leaf 8589934593))) (.node (.node (.leaf 34359738373) (.leaf 11) .zero .zero .zero
  .zero .zero .zero) .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296))
  (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf
  47244640266) .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912)
  .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero
  .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero
  .zero (.leaf 10) .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 8589934592)) (.node
  (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf 47244640259) (.leaf 21474836483)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 21474836482))) (.node (.node (.leaf 8589934592)
  (.leaf 47244640259) (.leaf 17179869186) (.leaf 8589934592) (.leaf 12884901891) (.leaf 42949672976)
  (.leaf 8589934592) (.leaf 47244640259)) (.node (.leaf 73014444035) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 47244640272) (.leaf 8589934592) (.leaf 42949672963) (.leaf 73014444034) (.leaf
  8589934592)) (.node (.leaf 17179869187) (.leaf 21474836496) (.leaf 8589934592) (.leaf 21474836483)
  (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035) (.leaf 17179869206)) (.node (.leaf
  8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf 18446744069414584320) (.leaf
  18446744073709551615) (.leaf 15032385541) (.leaf 12884901918) (.leaf 18446744069414584362) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 15032385540) (.leaf 12884901912) (.leaf 18446744069414584356)) (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 15032385552) (.leaf 12884901888)
  (.leaf 18446744069414584338) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  9223372114164187135)) (.node (.leaf 25769803779) (.leaf 51539607555) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  17179869183) (.leaf 12884901888))) (.node (.node (.leaf 12884901900) (.leaf 12884901912) (.leaf
  12884901930) (.leaf 12884901894) (.leaf 12884901906) (.leaf 12884901918) (.leaf 12884901924)
  (.leaf 12884901888)) (.node (.leaf 12884901894) (.leaf 12884901912) (.leaf 18446744069414584350)
  (.leaf 18446744073709551615) (.leaf 17179869183) (.leaf 12884901900) (.leaf 12884901906) (.leaf
  12884901924)) (.node (.leaf 42) .zero .zero .zero .zero .zero .zero .zero) .zero (.node (.leaf
  12884901904) (.leaf 8589934616) (.leaf 77309411339) (.leaf 42949672976) (.leaf 73014444056) (.leaf
  128849018891) .zero .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero .zero .zero
  .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387)
  (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf
  2321078057832165408) (.leaf 3251654099987341369) (.leaf 3605747366619848758) (.leaf
  734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf 3616707405480668426) (.leaf
  4119984638284935200) (.leaf 3677804960540601632) (.leaf 3467826899650686240) (.leaf
  3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard13Out : WSlab :=
(shard13In.patchWords [(318, 50), (369, 13), (438, 0), (581, 34359738404), (582, 34359738379), (583,
  4294967299), (584, 4294967300), (589, 25769803781), (590, 25769803804), (595, 21474836524), (596,
  4294967297), (615, 68719476753), (616, 21474836484), (914, 9223372058329612288), (915,
  9223372109869219839), (916, 15032385553), (917, 8589934592), (918, 8589934604), (919,
  42949673002), (920, 47244640256), (921, 68719476742), (922, 47244640280), (923,
  18446744069414584350), (928, 25769803779), (929, 77309411330), (930, 128849018883), (932,
  51539607562), (933, 77309411339), (934, 154618822672), (935, 180388626442), (936, 15032385540),
  (937, 8589934616), (938, 18446744069414584356), (941, 18446744071562067972), (942,
  18446744073709551615), (943, 18446744073709551615), (946, 18446744071562067984), (947,
  18446744073709551615), (948, 18446744073709551615), (952, 18446744073709551615), (953,
  18446744073709551615), (958, 18446744073709551615), (959, 18446744073709551615), (960,
  18446744073709551615), (961, 18446744073709551615), (962, 18446744073709551615), (963,
  18446744073709551615), (964, 18446744073709551615), (965, 18446744073709551615), (966,
  18446744073709551615), (967, 18446744073709551615), (968, 18446744073709551615), (969,
  18446744073709551615), (970, 18446744073709551615), (972, 18446744073709551615), (973,
  18446744073709551615), (974, 18446744073709551615), (975, 18446744073709551615), (976,
  4294967295)])

@[expose] def shard13Memo : UCallMemo :=
  { fnId := 258, args := shard13Args, memIn := shard13In,
    rets := shard13Rets, memOut := shard13Out }

private theorem shard13_eval :
    interpUMemo 4 bvCdclUTbl [] 242 []
      (pushListRev shard13Args []) Kissat.NvCdcl.uf_258 shard13In =
      some (shard13Rets, shard13Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_resume_sparse_nosort` (shard 13, `6361` IR steps). -/
theorem shard13_run :
    USlabRun kbRawMod "kissat_resume_sparse_nosort" [i64] [i64]
      shard13Args shard13In shard13Rets shard13Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [])
    (fnId := 258) ?_ rfl rfl shard13_eval
  intro _ h; cases h

@[expose] def shard14Args : List Nat :=
  [6584]

@[expose] def shard14Rets : List Nat := [1]

@[expose] def shard14In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf
  17179869184) .zero .zero .zero (.leaf 132) .zero .zero .zero) .zero) .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12))
  (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 50) (.leaf 7736)))
  (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168)
  (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) .zero .zero .zero (.leaf 994) (.leaf 4294967295)
  .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336)
  .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576)
  (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf
  8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128)
  (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 13) .zero (.leaf 4294967295) (.leaf 8)
  .zero (.leaf 2) .zero) (.node (.leaf 1) .zero .zero .zero .zero .zero .zero (.leaf 1000))) (.node
  (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 5)) (.node .zero .zero
  (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero
  (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672)
  (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336))
  (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100)
  .zero) (.node .zero (.leaf 8657) (.leaf 1) (.leaf 43285) .zero .zero .zero .zero) .zero) (.node
  (.node .zero .zero .zero .zero .zero (.leaf 199985) .zero .zero) (.node .zero (.leaf
  18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf
  16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf
  4917737553920) (.leaf 1145) (.leaf 4917737553920) .zero (.leaf 1145) (.leaf 4913442586624)) (.node
  .zero (.leaf 4294967296) (.leaf 2) (.leaf 12884901888) .zero (.leaf 2) .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744071562067972) (.leaf 18446744073709551615) .zero (.leaf
  21474836483)) (.node (.leaf 47244640272) (.leaf 11) .zero .zero .zero .zero (.leaf 12884901888)
  (.leaf 1)) (.node (.leaf 8589934592) .zero .zero .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf
  34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887) (.leaf
  18446744073709551615) (.leaf 18446744069414584325) (.leaf 18446744073709551615) (.leaf
  17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero .zero
  (.leaf 2) .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584331)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738404) (.leaf 34359738379) (.leaf 4294967299)) (.node (.leaf 4294967300) .zero .zero .zero
  .zero (.leaf 25769803781) (.leaf 25769803804) .zero) (.node .zero .zero .zero (.leaf 21474836524)
  (.leaf 4294967297) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 68719476753)) (.node (.leaf 21474836484) (.leaf
  47244640266) (.leaf 18446744069414584323) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  21474836484)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 21474836483) (.leaf 68719476747) (.leaf 47244640266) (.leaf
  73014444048) (.leaf 18446744069414584323)) (.node (.leaf 21474836479) .zero .zero .zero .zero
  .zero .zero (.leaf 8589934593))) (.node (.node (.leaf 34359738373) (.leaf 11) .zero .zero .zero
  .zero .zero .zero) .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296))
  (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf
  47244640266) .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912)
  .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero
  .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero
  .zero (.leaf 10) .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 8589934592)) (.node
  (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf 47244640259) (.leaf 21474836483)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 21474836482))) (.node (.node (.leaf 8589934592)
  (.leaf 47244640259) (.leaf 17179869186) (.leaf 8589934592) (.leaf 12884901891) (.leaf 42949672976)
  (.leaf 8589934592) (.leaf 47244640259)) (.node (.leaf 73014444035) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 47244640272) (.leaf 8589934592) (.leaf 42949672963) (.leaf 73014444034) (.leaf
  8589934592)) (.node (.leaf 17179869187) (.leaf 21474836496) (.leaf 8589934592) (.leaf 21474836483)
  (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035) (.leaf 17179869206)) (.node (.leaf
  8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf 9223372058329612288) (.leaf
  9223372109869219839) (.leaf 15032385553) (.leaf 8589934592) (.leaf 8589934604) (.leaf
  42949673002)) (.node (.leaf 47244640256) (.leaf 68719476742) (.leaf 47244640280) (.leaf
  18446744069414584350) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 25769803779) (.leaf 77309411330)
  (.leaf 128849018883) (.leaf 18446744073709551615) (.leaf 51539607562) (.leaf 77309411339) (.leaf
  154618822672) (.leaf 180388626442)) (.node (.leaf 15032385540) (.leaf 8589934616) (.leaf
  18446744069414584356) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744071562067972) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744071562067984) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 9223372114164187135)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 4294967295) .zero .zero .zero
  .zero .zero .zero .zero) .zero (.node (.leaf 12884901904) (.leaf 8589934616) (.leaf 77309411339)
  (.leaf 42949672976) (.leaf 73014444056) (.leaf 128849018891) .zero .zero) .zero .zero .zero))
  (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776) (.leaf
  2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944) (.leaf
  2321078062128574986) (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf
  3251654099987341369) (.leaf 3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf
  3467834579052011570) (.leaf 3616707405480668426) (.leaf 4119984638284935200) (.leaf
  3677804960540601632) (.leaf 3467826899650686240) (.leaf 3616721592175833866) (.leaf
  734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard14Out : WSlab :=
(shard14In.patchWords [(48, 1125917086711808), (318, 86), (369, 49), (453, 32), (581, 34359738446),
  (582, 34359738424), (589, 25769803826), (590, 25769803846), (615, 4294967302), (627, 68719476747),
  (639, 68719476747), (663, 0), (664, 0), (665, 0), (666, 0), (667, 0), (668, 0), (916,
  18446744071562067985), (917, 18446744073709551615), (918, 18446744073709551615), (919,
  18446744073709551615), (920, 18446744073709551615), (921, 18446744073709551615), (922,
  18446744073709551615), (923, 18446744073709551615), (928, 18446744073709551615), (929,
  18446744073709551615), (930, 18446744073709551615), (932, 18446744073709551615), (933,
  18446744073709551615), (934, 18446744073709551615), (935, 18446744073709551615), (939, 3), (940,
  51539607554), (941, 180388626434), (942, 10), (943, 25769803787), (944, 103079215120), (945,
  128849018891), (946, 18446744073709551615), (949, 25769803779), (950, 77309411330), (951,
  128849018883), (953, 51539607562), (954, 77309411339), (955, 154618822672), (956, 180388626442)])

@[expose] def shard14Memo : UCallMemo :=
  { fnId := 252, args := shard14Args, memIn := shard14In,
    rets := shard14Rets, memOut := shard14Out }

private theorem shard14_eval :
    interpUMemo 4 bvCdclUTbl [] 242 []
      (pushListRev shard14Args []) Kissat.NvCdcl.uf_252 shard14In =
      some (shard14Rets, shard14Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_substitute` (shard 14, `10570` IR steps). -/
theorem shard14_run :
    USlabRun kbRawMod "kissat_substitute" [i64] [i64]
      shard14Args shard14In shard14Rets shard14Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [])
    (fnId := 252) ?_ rfl rfl shard14_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
