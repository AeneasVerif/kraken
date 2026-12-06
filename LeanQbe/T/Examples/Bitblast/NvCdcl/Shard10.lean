/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard10: 5864 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_analyze` (5864)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard19Args : List Nat :=
  [6584]

@[expose] def shard19Rets : List Nat := [1]

@[expose] def shard19In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775810) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf
  1125917086711809) .zero .zero .zero (.leaf 239) .zero .zero .zero) .zero) .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12))
  (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 70) (.leaf 7736)))
  (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168)
  (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) (.leaf 4) (.leaf 3) (.leaf 2) (.leaf 961) (.leaf
  18) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf
  8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf
  8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf
  12128) (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 33) .zero (.leaf 4294967295) (.leaf
  8) .zero (.leaf 2) .zero) (.node .zero (.leaf 2) .zero .zero .zero .zero .zero (.leaf 1000)))
  (.node (.node .zero (.leaf 1) (.leaf 11) (.leaf 1) (.leaf 8) (.leaf 5) (.leaf 3) (.leaf 5)) (.node
  .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1)
  .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node
  (.leaf 12) .zero .zero (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node
  (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf
  12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) .zero (.leaf 100) .zero) (.node .zero
  (.leaf 8657) (.leaf 1) (.leaf 43285) .zero .zero .zero .zero) .zero) (.node (.node .zero .zero
  .zero .zero .zero (.leaf 32) .zero (.leaf 2194761777152)) (.node (.leaf 4278255616) (.leaf
  18374967954648399617) .zero .zero .zero .zero .zero .zero) (.node .zero .zero (.leaf
  1099528404736) (.leaf 16777217) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf
  17196712193) (.leaf 4917737553920) (.leaf 1145) (.leaf 4917737553920) .zero (.leaf 1145) (.leaf
  4913442586624)) (.node .zero (.leaf 8589934592) (.leaf 1) (.leaf 8589934592) .zero (.leaf 1) .zero
  .zero) (.node (.leaf 133143986175) (.leaf 18446744071562067985) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero
  (.leaf 21474836496)) (.node (.leaf 12884901898) (.leaf 11) .zero .zero .zero .zero (.leaf
  12884901888) (.leaf 1)) (.node (.leaf 8589934592) .zero .zero .zero .zero (.leaf 68719476758)
  (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero
  .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887)
  (.leaf 18446744073709551615) (.leaf 18446744069414584325) (.leaf 18446744073709551615) (.leaf
  17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero .zero
  (.leaf 2) .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584330)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738413) (.leaf 34359738425) (.leaf 4294967335)) (.node (.leaf 21474836545) .zero .zero .zero
  .zero (.leaf 25769803779) (.leaf 25769803787) .zero) (.node .zero .zero .zero (.leaf 4294967298)
  (.leaf 4294967318) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 68719476741)) (.node (.leaf 47244640266) (.leaf
  73014444036) (.leaf 8589934595) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836484)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  68719476747) (.leaf 68719476747) (.leaf 47244640266) (.leaf 73014444048) (.leaf
  18446744069414584323)) (.node (.leaf 21474836479) .zero .zero .zero .zero .zero .zero (.leaf
  68719476747))) (.node (.node (.leaf 34359738373) (.leaf 11) .zero .zero .zero .zero .zero .zero)
  .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296)) (.node (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf 47244640266) .zero
  .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero .zero) (.node
  (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero (.leaf
  4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero .zero (.leaf
  10) .zero .zero (.leaf 21474836480)) (.node .zero .zero (.leaf 5564007421553296200) (.leaf 1)
  .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408)) (.node .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 500) .zero .zero) (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 8589934592)) (.node (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 47244640261) (.leaf 8589934592) (.leaf 8589934595) (.leaf 42949672965)))
  (.node (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 17179869195) (.leaf 8589934592) (.leaf
  42949672963) (.leaf 68719476739) (.leaf 8589934592) (.leaf 47244640259)) (.node (.leaf
  73014444035) (.leaf 8589934592) (.leaf 47244640259) (.leaf 68719476738) (.leaf 8589934592) (.leaf
  42949672963) (.leaf 73014444034) (.leaf 8589934592)) (.node (.leaf 17179869187) (.leaf
  21474836496) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf
  73014444035) (.leaf 17179869206)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf
  98784247824) .zero .zero .zero .zero .zero) .zero .zero .zero .zero) .zero (.node .zero .zero
  (.node .zero .zero (.leaf 18446744069414584320) (.leaf 19327352836) (.leaf 8589934592) (.leaf
  68719476778) (.leaf 18446744069414584344) (.leaf 17179869183)) (.node (.leaf 68719476766) (.leaf
  8589934628) (.leaf 18446744069414584338) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744071562067973) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 9223372109869219839) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 47244640255) (.leaf 47244640268)
  (.leaf 47244640274) (.leaf 42949672996) (.leaf 18446744069414584362) (.leaf 18446744073709551615)
  (.leaf 47244640255) (.leaf 47244640280)) (.node (.leaf 47244640262) (.leaf 42949672990) (.leaf
  9223372109869219840) (.leaf 25769803779) (.leaf 51539607554) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 3) (.leaf 51539607554) (.leaf 180388626434))) (.node (.node (.leaf
  103079215120) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 25769803779)) (.node (.leaf 77309411330) (.leaf 128849018883) (.leaf
  154618822672) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 45097156624)) (.node (.leaf
  18446744069414584320) (.leaf 9223372062624579583) (.leaf 180388626442) (.leaf 128849018891) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 47244640255) (.leaf 42949672984)) (.node
  (.leaf 47244640268) (.leaf 47244640274) (.leaf 18446744069414584356) (.leaf 4294967295) .zero
  .zero .zero .zero) (.node (.leaf 8589934597) (.leaf 47244640268) (.leaf 77309411330) (.leaf
  68719476746) (.leaf 73014444056) (.leaf 128849018891) .zero .zero) .zero .zero .zero)) (.node
  (.node (.node .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776) (.leaf
  2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944) (.leaf
  2321078062128574986) (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf
  3251654099987341369) (.leaf 3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf
  3467834579052011570) (.leaf 3616707405480668426) (.leaf 4119984638284935200) (.leaf
  3677804960540601632) (.leaf 3467826899650686240) (.leaf 3616721592175833866) (.leaf
  734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard19Out : WSlab :=
(shard19In.patchWords [(25, 2), (27, 4536524183238306033), (29, 4607182328728024861), (329, 3),
  (330, 2), (331, 1), (335, 2), (353, 1), (354, 2), (355, 1), (369, 31), (374, 3), (389, 1), (390,
  6), (391, 9), (402, 4584391475231203080), (403, 4606909473368055560), (404, 4532020583610935537),
  (405, 4607182328728024861), (410, 1), (453, 3), (454, 5), (455, 2194728288256), (456, 33488896),
  (466, 280375481859840), (481, 0), (483, 4294967296), (488, 18446744073709551615), (490,
  9223372114164187135), (496, 12884901899), (509, 73014444043), (510, 4294967295), (530,
  8589934597), (531, 8), (537, 34359738370), (558, 25769803776), (559, 7), (560, 34359738368), (562,
  9), (590, 30064771083), (596, 8589934614), (603, 4294967297), (604, 8589934594), (605,
  12884901893), (606, 17179869192), (627, 8589934593), (628, 34359738373), (629, 47244640264), (639,
  8589934603), (922, 9223372109869219858), (925, 9223372086246899717)])

@[expose] def shard19Memo : UCallMemo :=
  { fnId := 191, args := shard19Args, memIn := shard19In,
    rets := shard19Rets, memOut := shard19Out }

private theorem shard19_eval :
    interpUMemo 4 bvCdclUTbl [] 153 []
      (pushListRev shard19Args []) Kissat.NvCdcl.uf_191 shard19In =
      some (shard19Rets, shard19Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_analyze` (shard 19, `5864` IR steps). -/
theorem shard19_run :
    USlabRun kbRawMod "kissat_analyze" [i64] [i64]
      shard19Args shard19In shard19Rets shard19Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [])
    (fnId := 191) ?_ rfl rfl shard19_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
