/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard09
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard10
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard11: 10697 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_search` (10697)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard20Args : List Nat :=
  [6584]

@[expose] def shard20Rets : List Nat := [20]

@[expose] def shard20In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero (.leaf 1)) (.node (.leaf
  1125917086711809) .zero .zero .zero (.leaf 132) .zero .zero .zero) .zero) .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12))
  (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 122) (.leaf
  7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf
  10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) .zero .zero .zero (.leaf 994) (.leaf
  4294967295) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688)
  (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf
  8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf
  12128) (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 85) .zero (.leaf 4294967295) (.leaf
  8) .zero (.leaf 2) .zero) (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 1000))) (.node
  (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 5)) (.node .zero .zero
  (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero
  (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672)
  (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336))
  (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) .zero (.leaf 100) .zero) (.node .zero (.leaf
  8657) (.leaf 1) (.leaf 43285) .zero .zero .zero .zero) .zero) (.node (.node .zero .zero .zero
  .zero .zero (.leaf 32) .zero .zero) (.node .zero (.leaf 18374967954648334336) .zero .zero .zero
  .zero .zero .zero) (.node .zero .zero .zero (.leaf 16777216) .zero .zero .zero .zero) (.node
  (.leaf 72340172838076673) (.leaf 17196712193) (.leaf 4917737553920) (.leaf 1145) (.leaf
  4917737553920) .zero (.leaf 1145) (.leaf 4913442586624)) (.node .zero (.leaf 4294967296) (.leaf 2)
  (.leaf 12884901888) .zero (.leaf 2) .zero .zero) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744071562067972) (.leaf 18446744073709551615) .zero (.leaf 21474836483)) (.node (.leaf
  47244640272) (.leaf 11) .zero .zero .zero .zero (.leaf 12884901888) (.leaf 1)) (.node (.leaf
  8589934592) .zero .zero .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node
  (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node
  (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf
  21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf 18446744073709551615) (.leaf
  18446744069414584321) (.leaf 12884901887) (.leaf 18446744073709551615) (.leaf
  18446744069414584325) (.leaf 18446744073709551615) (.leaf 17179869186) (.leaf 12884901887)) (.node
  (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf 4294967296) (.leaf 2)) (.node
  (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero .zero (.leaf 2) .zero) (.node .zero
  .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584331) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf 34359738482) (.leaf 34359738460)
  (.leaf 4294967299)) (.node (.leaf 4294967300) .zero .zero .zero .zero (.leaf 25769803862) (.leaf
  25769803882) .zero) (.node .zero .zero .zero (.leaf 21474836524) (.leaf 4294967297) .zero .zero
  .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf
  30064771078) (.leaf 38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf
  64424509454) (.leaf 73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830)
  (.leaf 4294967302)) (.node (.leaf 21474836484) (.leaf 47244640266) (.leaf 18446744069414584323)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 21474836484)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 68719476747) (.leaf 68719476747) (.leaf
  47244640266) (.leaf 73014444048) (.leaf 18446744069414584323)) (.node (.leaf 21474836479) .zero
  .zero .zero .zero .zero .zero (.leaf 68719476747))) (.node (.node (.leaf 34359738373) (.leaf 11)
  .zero .zero .zero .zero .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero (.leaf
  4602678819172646912) .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf
  4604930618986332160) .zero .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero
  .zero (.node .zero .zero .zero .zero (.leaf 10) .zero .zero (.leaf 21474836480)) .zero .zero
  (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 8589934592)) (.node (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf
  47244640259) (.leaf 21474836483) (.leaf 8589934592) (.leaf 42949672963) (.leaf 21474836482)))
  (.node (.node (.leaf 8589934592) (.leaf 47244640259) (.leaf 17179869186) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 42949672976) (.leaf 8589934592) (.leaf 47244640259)) (.node (.leaf
  73014444035) (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640272) (.leaf 8589934592) (.leaf
  42949672963) (.leaf 73014444034) (.leaf 8589934592)) (.node (.leaf 17179869187) (.leaf
  21474836496) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf
  73014444035) (.leaf 17179869206)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf
  98784247824) .zero .zero .zero .zero .zero) .zero .zero .zero .zero) .zero (.node .zero .zero
  (.node .zero .zero (.leaf 9223372058329612288) (.leaf 9223372109869219839) (.leaf
  18446744071562067985) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 15032385540) (.leaf 8589934616)
  (.leaf 18446744069414584356) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 3) (.leaf 51539607554) (.leaf 180388626434))) (.node (.node (.leaf
  10) (.leaf 25769803787) (.leaf 103079215120) (.leaf 128849018891) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 25769803779)) (.node (.leaf
  77309411330) (.leaf 128849018883) (.leaf 18446744073709551615) (.leaf 51539607562) (.leaf
  77309411339) (.leaf 154618822672) (.leaf 180388626442) (.leaf 18446744073709551615)) (.node (.leaf
  4294967295) .zero .zero .zero .zero .zero .zero .zero) .zero (.node (.leaf 12884901904) (.leaf
  8589934616) (.leaf 77309411339) (.leaf 42949672976) (.leaf 73014444056) (.leaf 128849018891) .zero
  .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf
  3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf
  3467831280516934944) (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf
  2321078057832165408) (.leaf 3251654099987341369) (.leaf 3605747366619848758) (.leaf
  734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf 3616707405480668426) (.leaf
  4119984638284935200) (.leaf 3677804960540601632) (.leaf 3467826899650686240) (.leaf
  3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard20Out : WSlab :=
(shard20In.patchWords [(24, 9223372036854775811), (25, 3), (27, 4539475544231527786), (29,
  4607182148586741918), (47, 0), (52, 239), (318, 70), (329, 2), (330, 1), (332, 956), (333, 6),
  (335, 1), (353, 4), (354, 4), (355, 1), (369, 31), (374, 3), (375, 2), (377, 2), (385, 1), (386,
  39), (387, 4294967295), (388, 4294967295), (389, 4294967295), (390, 0), (391, 12), (402,
  4583870146949769981), (403, 4606388145086622462), (404, 4532020465552363761), (405,
  4607182148586741918), (410, 0), (439, 1), (440, 1), (453, 3), (454, 5), (455, 280384038305792),
  (456, 4278255616), (457, 18374967954648334847), (466, 1099511693568), (467, 16777471), (474,
  4913442586624), (475, 1144), (476, 4913442586624), (478, 1144), (481, 0), (482, 0), (483, 0),
  (485, 0), (492, 18446744073709551615), (495, 8589934602), (496, 12884901899), (502, 4294967296),
  (504, 0), (509, 73014444042), (510, 4294967295), (530, 8589934597), (531, 8), (537, 34359738370),
  (545, 18446744073709551615), (546, 18446744073709551615), (548, 18446744073709551615), (551,
  18446744073709551615), (552, 18446744073709551615), (553, 18446744073709551615), (558,
  51539607552), (559, 7), (560, 47244640256), (562, 9), (572, 51539607551), (573,
  18446744069414584330), (581, 34359738413), (582, 34359738425), (583, 4294967335), (584,
  4294967361), (589, 25769803779), (590, 30064771083), (595, 4294967298), (596, 25769803798), (603,
  25769803777), (604, 34359738373), (605, 12884901893), (606, 17179869192), (615, 68719476741),
  (616, 47244640266), (617, 73014444036), (618, 8589934595), (627, 21474836481), (628, 34359738373),
  (629, 47244640264), (639, 8589934603), (663, 4294967296), (664, 12884901890), (665, 21474836484),
  (666, 30064771078), (667, 38654705672), (668, 47244640266), (730, 5564007421553296200), (731, 1),
  (733, 4607182418800017408), (735, 4607182418800017408), (737, 4607182418800017408), (739,
  4607182418800017408), (741, 500), (763, 12884901891), (764, 21474836491), (766, 8589934595), (767,
  21474836490), (769, 8589934595), (770, 17179869195), (772, 42949672963), (773, 68719476739), (775,
  12884901891), (776, 47244640273), (778, 47244640259), (779, 68719476738), (781, 8589934595), (782,
  42949672977), (914, 18446744069414584320), (915, 19327352836), (916, 68719476736), (917,
  8589934616), (918, 18446744069414584332), (919, 73014444031), (920, 8589934628), (921,
  9223372109869219858), (922, 25769803779), (925, 9223372086246899717), (926, 180388626434), (927,
  128849018883), (933, 9223372109869219839), (936, 47244640255), (937, 47244640268), (938,
  47244640274), (939, 42949672996), (940, 18446744069414584362), (942, 47244640255), (943,
  47244640280), (944, 47244640262), (945, 42949672990), (946, 9223372109869219840), (960,
  103079215120), (961, 18446744073709551615), (962, 18446744073709551615), (963,
  18446744073709551615), (970, 154618822672), (971, 18446744073709551615), (972,
  18446744073709551615), (973, 18446744073709551615), (974, 18446744073709551615), (975,
  45097156624), (976, 18446744069414584320), (977, 9223372062624579583), (978, 180388626442), (979,
  128849018891), (980, 18446744073709551615), (981, 18446744073709551615), (982, 47244640255), (983,
  42949672984), (984, 47244640268), (985, 47244640274), (986, 18446744069414584356), (987,
  4294967295), (992, 12884901905), (993, 42949672990), (994, 51539607554), (995, 68719476746)])

@[expose] def shard20Memo : UCallMemo :=
  { fnId := 451, args := shard20Args, memIn := shard20In,
    rets := shard20Rets, memOut := shard20Out }

private theorem shard20_eval :
    interpUMemo 4 bvCdclUTbl [shard18Memo, shard19Memo] 236 []
      (pushListRev shard20Args []) Kissat.NvCdcl.uf_451 shard20In =
      some (shard20Rets, shard20Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_search` (shard 20, `10697` IR steps). -/
theorem shard20_run :
    USlabRun kbRawMod "kissat_search" [i64] [i64]
      shard20Args shard20In shard20Rets shard20Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [shard18Memo, shard19Memo])
    (fnId := 451) ?_ rfl rfl shard20_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hsig; exact shard18_run
  · cases hsig; exact shard19_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
