/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard03: 12515 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_lucky_scan` (4869) + `kissat_sparse_collect` (7646)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard5Args : List Nat :=
  [6584, 0, 1]

@[expose] def shard5Rets : List Nat := [0]

@[expose] def shard5In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node
  (.leaf 9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero
  (.leaf 318) (.leaf 160) (.leaf 72) (.leaf 49) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf
  7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10112) (.leaf 11384) (.leaf 12024)) (.node
  (.leaf 8168) (.leaf 1) (.leaf 1) .zero (.leaf 1024) (.leaf 4294967295) .zero .zero) (.node
  (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336) .zero (.leaf
  4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576) (.leaf 1024)
  (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf 8504)
  (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12120) (.leaf
  9792) (.leaf 54) (.leaf 8)) (.node .zero .zero .zero (.leaf 4294967295) (.leaf 12) .zero .zero
  (.leaf 1)) (.node (.leaf 1) .zero .zero .zero .zero .zero .zero (.leaf 1000))) (.node (.node
  .zero .zero .zero (.leaf 1) (.leaf 11) (.leaf 11) (.leaf 5) (.leaf 5)) (.node .zero .zero (.leaf
  1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero
  (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672)
  (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336))
  (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100)
  .zero) (.node .zero (.leaf 2000) .zero (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero
  (.node .zero (.leaf 18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero
  .zero .zero (.leaf 16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf
  17196712193) (.leaf 8766028251136) (.leaf 2041) (.leaf 8766028251136) .zero (.leaf 2041) (.leaf
  8761733283840)) .zero (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero (.leaf 22)) (.node .zero (.leaf 11) .zero .zero .zero .zero .zero
  .zero) (.node .zero .zero .zero .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf
  34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887) (.leaf
  18446744073709551615) (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf 17179869186)
  (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744069414584331) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero
  .zero .zero .zero) (.node .zero .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738389) (.leaf 34359738369) (.leaf 34359738405)) (.node (.leaf 34359738377) .zero .zero
  .zero .zero (.leaf 17179869201) (.leaf 17179869213) .zero) (.node .zero .zero .zero (.leaf
  17179869217) (.leaf 17179869229) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296)
  (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 21474836483)) (.node (.leaf 8589934602) (.leaf
  68719476747) (.leaf 73014444036) .zero .zero .zero .zero .zero) .zero .zero) (.node .zero .zero
  .zero .zero (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero .zero) (.node
  (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero (.leaf
  4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero .zero .zero
  .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 8589934592) (.leaf 12884901891) (.leaf 42949672964) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 47244640261) (.leaf 8589934592) (.leaf 8589934595))
  (.node (.leaf 42949672965) (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640260) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 68719476746) (.leaf 8589934592))) (.node (.node (.leaf
  12884901891) (.leaf 73014444043) (.leaf 8589934592) (.leaf 8589934595) (.leaf 68719476747)
  (.leaf 8589934592) (.leaf 8589934595) (.leaf 73014444042)) (.node (.leaf 8589934592) (.leaf
  21474836483) (.leaf 94489280528) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825)
  (.leaf 8589934592) (.leaf 17179869187)) (.node (.leaf 94489280529) (.leaf 8589934592) (.leaf
  17179869187) (.leaf 98784247824) .zero .zero .zero .zero) .zero .zero .zero .zero .zero) .zero
  (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 17179869184)) (.node (.leaf
  21474836480) (.leaf 42949672966) (.leaf 47244640280) (.leaf 12884901918) (.leaf 8589934598)
  (.leaf 68719476748) (.leaf 73014444080) (.leaf 12884901942)) (.node (.leaf 8589934616) (.leaf
  21474836522) (.leaf 17179869196) (.leaf 47244640274) (.leaf 42949672996) (.leaf 12884901930)
  (.leaf 8589934622) (.leaf 21474836516)) (.node (.leaf 17179869232) (.leaf 12884901954) (.leaf
  8589934592) (.leaf 73014444050) (.leaf 68719476796) (.leaf 21474836546) (.leaf 17179869238)
  (.leaf 73014444092)) (.node (.leaf 68719476796) (.leaf 21474836546) (.leaf 17179869238) (.leaf
  60) .zero .zero .zero .zero) .zero .zero) .zero) (.node (.node (.node .zero .zero .zero .zero
  .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf
  3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf
  3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] def shard5Out : WSlab :=
  (shard5In.patchWords [(52, 32), (318, 77), (332, 1016), (333, 36), (369, 28), (377, 2), (495,
  12884901910), (496, 42949672964), (497, 17), (502, 4294967296), (503, 2), (504, 12884901888),
  (506, 4), (565, 4294967296), (566, 2), (572, 17179869183), (573, 18446744069414584324), (581,
  21), (583, 25769803813), (584, 25769803785), (589, 25769803793), (590, 25769803825), (595,
  25769803833), (596, 25769803841), (601, 17179869257), (663, 4294967296), (664, 12884901890),
  (665, 21474836484), (666, 30064771078), (667, 38654705672), (668, 47244640266), (759,
  21474836483), (760, 8589934602), (762, 17179869187), (763, 8589934603), (771, 47244640259),
  (772, 8589934608), (774, 42949672963), (775, 8589934609), (777, 68719476739), (778,
  21474836502), (783, 73014444035), (784, 17179869206), (917, 73014444044), (918,
  18446744069414584374), (919, 17179869183), (922, 18446744069414584332), (923,
  18446744073709551615), (924, 18446744073709551615), (925, 18446744073709551615), (926,
  18446744073709551615), (927, 18446744073709551615), (928, 18446744073709551615), (929,
  17179869183), (931, 68719476754), (932, 18446744069414584386), (933, 18446744073709551615),
  (934, 18446744073709551615), (935, 17179869183), (936, 8589934622), (937, 17179869220), (938,
  18446744069414584338), (939, 25769803775), (940, 17179869232), (941, 47244640322), (942,
  18446744069414584356), (943, 25769803775), (944, 17179869238), (945, 42949673020), (946,
  18446744069414584362), (947, 77309411327), (948, 68719476796), (949, 48), (991, 68719476758),
  (992, 47244640304), (993, 77309411332), (994, 47244640272), (995, 73014444068), (996,
  180388626442)])

@[expose] def shard5Memo : UCallMemo :=
  { fnId := 196, args := shard5Args, memIn := shard5In,
    rets := shard5Rets, memOut := shard5Out }

private theorem shard5_eval :
    interpUMemo 3 bvCdclUTbl [] 92 [] (pushListRev shard5Args []) Kissat.NvCdcl.uf_196 shard5In =
      some (shard5Rets, shard5Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky_scan` (shard 5, `4869` IR steps). -/
theorem shard5_run :
    USlabRun kbRawMod "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard5Args shard5In shard5Rets shard5Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := []) (fnId := 196) ?_ rfl rfl shard5_eval
  intro _ h; cases h

@[expose] def shard7Args : List Nat :=
  [6584]

@[expose] def shard7Rets : List Nat := [0]

@[expose] def shard7In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node
  (.leaf 9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero (.node .zero .zero .zero .zero (.leaf 116) .zero .zero .zero) .zero) .zero .zero
  .zero (.node .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf 318) (.leaf 160) (.leaf 72)
  (.leaf 109) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056)
  (.leaf 8728) (.leaf 10112) (.leaf 11384) (.leaf 12024)) (.node (.leaf 8168) (.leaf 1) (.leaf 1)
  .zero (.leaf 994) .zero .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824)
  (.leaf 9688) (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero
  (.leaf 1024) (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero
  (.leaf 8112) (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf
  9016) (.leaf 8392) (.leaf 12120) (.leaf 9792) (.leaf 54) (.leaf 8)) (.node .zero (.leaf 60)
  .zero (.leaf 4294967295) (.leaf 12) .zero .zero (.leaf 1)) (.node .zero (.leaf 2) .zero .zero
  .zero .zero .zero (.leaf 1000))) (.node (.node .zero .zero .zero (.leaf 1) (.leaf 11) (.leaf 11)
  (.leaf 5) (.leaf 5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf
  6)) (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408)
  .zero (.leaf 12)) (.node (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920)
  (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf
  9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf
  10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 2000) .zero (.leaf
  5000) .zero .zero .zero .zero) .zero) (.node .zero (.node .zero (.leaf 18374967954648334336)
  .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf 16777216) .zero .zero .zero
  .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf 8766028251136) (.leaf 2041)
  (.leaf 8766028251136) .zero (.leaf 2041) (.leaf 8761733283840)) .zero (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  68719476758)) (.node (.leaf 47244640261) (.leaf 2) .zero .zero .zero .zero (.leaf 17179869184)
  (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 1) .zero .zero (.leaf 68719476758) (.leaf 23)
  (.leaf 34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887) (.leaf
  18446744073709551615) (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf 17179869186)
  (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744069414584331) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero
  (.leaf 4294967296) (.leaf 3) .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf
  18446744069414584331) (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738465) (.leaf 34359738457) (.leaf 8589934629)) (.node (.leaf 8589934601) .zero .zero .zero
  .zero (.leaf 25769803793) (.leaf 25769803825) .zero) (.node .zero .zero .zero (.leaf
  34359738425) (.leaf 17179869249) .zero .zero .zero) (.node .zero (.leaf 17179869257) .zero
  (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf
  73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830) (.leaf 21474836483))
  (.node (.leaf 8589934602) (.leaf 68719476747) (.leaf 73014444036) .zero .zero .zero .zero .zero)
  .zero .zero) (.node .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf
  4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672) (.leaf 47244640266) .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf
  4602678819172646912) .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf
  4604930618986332160) .zero .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero
  .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 21474836480)) .zero .zero (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 8589934592) (.leaf
  42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf 47244640259) (.leaf 21474836483)
  (.leaf 8589934592) (.leaf 42949672963)) (.node (.leaf 21474836482) (.leaf 8589934592) (.leaf
  47244640259) (.leaf 17179869186) (.leaf 8589934592) (.leaf 12884901891) (.leaf 42949672976)
  (.leaf 8589934592))) (.node (.node (.leaf 47244640259) (.leaf 73014444035) (.leaf 8589934592)
  (.leaf 8589934595) (.leaf 47244640272) (.leaf 8589934592) (.leaf 42949672963) (.leaf
  73014444034)) (.node (.leaf 8589934592) (.leaf 68719476739) (.leaf 21474836502) (.leaf
  8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035))
  (.node (.leaf 17179869206) (.leaf 8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero) .zero (.node .zero (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 18446744069414584320)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 77309411327) (.leaf
  18446744069414584374) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  77309411327)) (.node (.leaf 21474836522) (.leaf 17179869196) (.leaf 18446744069414584320) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  73014444031) (.leaf 18446744069414584386) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  77309411327)) (.node (.leaf 17179869214) (.leaf 21474836498) (.leaf 18446744069414584326) (.leaf
  98784247807) (.leaf 17179869232) (.leaf 8589934658) (.leaf 12884901924) (.leaf 21474836504))
  (.node (.leaf 94489280566) (.leaf 18446744069414584380) (.leaf 18446744073709551615) (.leaf
  77309411327) (.leaf 68719476796) (.leaf 18446744069414584368) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 47244640255) (.leaf 47244640280) (.leaf 47244640262) (.leaf
  42949672990) (.leaf 47244640256))) (.node (.node (.leaf 42949672996) (.leaf 42949672972) (.leaf
  47244640298) (.leaf 18446744069414584338) (.leaf 18446744073709551615) (.leaf 4294967295) .zero
  .zero) .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12884901904)) (.node
  (.leaf 8589934616) (.leaf 77309411339) (.leaf 42949672976) (.leaf 73014444056) (.leaf
  128849018891) .zero .zero .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero
  .zero .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf
  3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf
  3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] def shard7Out : WSlab :=
  (shard7In.patchWords [(317, 48), (369, 72), (372, 8), (374, 2), (583, 4294967333), (584,
  4294967305), (595, 21474836537), (596, 4294967361), (601, 73), (615, 18446744073709551615),
  (616, 18446744073709551615), (617, 18446744073709551615), (618, 18446744073709551615), (619,
  18446744073709551615), (620, 18446744073709551615), (621, 18446744073709551615), (622,
  18446744073709551615), (623, 18446744073709551615), (624, 18446744073709551615), (625,
  18446744073709551615), (626, 18446744073709551615), (777, 17179869187), (778, 21474836496),
  (915, 9223372114164187135), (916, 18446744073709551615), (919, 17179869183), (920, 8589934592),
  (921, 8589934604), (922, 18446744069414584362), (929, 9223372109869219839), (930,
  18446744073709551615), (935, 17179869183), (936, 8589934598), (937, 12884901906), (938,
  18446744069414584350), (939, 9223372058329612287), (940, 103079215107), (941, 154618822658),
  (942, 18446744073709551615), (943, 9223372062624579583), (944, 18446744073709551615), (945,
  18446744073709551615), (947, 18446744073709551615), (948, 18446744073709551615), (949,
  18446744073709551615), (956, 47244640256), (957, 68719476742), (958, 47244640280), (959,
  42949672990), (960, 47244640268), (961, 68719476754), (962, 42949672996), (963,
  18446744069414584362)])

@[expose] def shard7Memo : UCallMemo :=
  { fnId := 140, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 3 bvCdclUTbl [] 227 [] (pushListRev shard7Args []) Kissat.NvCdcl.uf_140 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_sparse_collect` (shard 7, `7646` IR steps). -/
theorem shard7_run :
    USlabRun kbRawMod "kissat_sparse_collect" [i64] [i64]
      shard7Args shard7In shard7Rets shard7Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := []) (fnId := 140) ?_ rfl rfl shard7_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
