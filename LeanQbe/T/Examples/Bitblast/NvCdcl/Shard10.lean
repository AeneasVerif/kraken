/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard10: 10167 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_lucky_scan` (4356) + `kissat_analyze` (5811) (`<=
std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard16Args : List Nat :=
  [6584, 1, 1]

@[expose] def shard16Rets : List Nat := [0]

@[expose] def shard16In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node
  (.leaf 9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1)
  .zero .zero (.leaf 4) (.leaf 142) .zero .zero .zero) .zero) .zero .zero .zero (.node .zero .zero
  .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node
  (.leaf 13) (.leaf 12472) .zero (.leaf 318) (.leaf 160) (.leaf 48) (.leaf 56) (.leaf 7736)))
  (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10112)
  (.leaf 11384) (.leaf 12024)) (.node (.leaf 8168) (.leaf 1) (.leaf 1) .zero (.leaf 986) (.leaf
  36) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf
  8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf
  8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392)
  (.leaf 12120) (.leaf 9792) (.leaf 54) (.leaf 8)) (.node .zero (.leaf 19) .zero (.leaf
  4294967295) (.leaf 8) .zero (.leaf 2) .zero) (.node (.leaf 1) (.leaf 2) .zero .zero .zero .zero
  .zero (.leaf 1000))) (.node (.node .zero .zero .zero (.leaf 1) (.leaf 11) (.leaf 11) (.leaf 5)
  (.leaf 5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node
  .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf
  12)) (.node (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592)
  (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf
  7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) .zero
  (.leaf 100) .zero) (.node .zero (.leaf 8657) (.leaf 1) (.leaf 43285) .zero .zero .zero .zero)
  .zero) (.node (.node .zero .zero .zero .zero .zero (.leaf 199984) .zero .zero) (.node .zero
  (.leaf 18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero
  (.leaf 16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193)
  (.leaf 8766028251136) (.leaf 2041) (.leaf 8766028251136) .zero (.leaf 1657) (.leaf
  8761733283840)) .zero (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero (.leaf 12884901910)) (.node (.leaf 73014444036) (.leaf 10) .zero
  .zero .zero .zero (.leaf 4294967296) (.leaf 2)) (.node (.leaf 17179869184) .zero (.leaf 3) .zero
  .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node .zero
  .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf
  21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf 18446744073709551615) (.leaf
  18446744069414584321) (.leaf 12884901887) (.leaf 18446744073709551615) (.leaf
  18446744069414584325) (.leaf 38654705663) (.leaf 17179869186) (.leaf 12884901887)) (.node (.leaf
  18446744069414584325) (.leaf 38654705663) (.leaf 18446744073709551615) (.leaf
  18446744069414584331) (.leaf 18446744073709551615) .zero (.leaf 4294967296) (.leaf 2)) (.node
  (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero (.leaf 4294967296) (.leaf 2)
  .zero) (.node .zero .zero .zero .zero (.leaf 17179869183) (.leaf 18446744069414584324) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf 36) (.leaf 34359738379)
  (.leaf 12884901941)) (.node (.leaf 12884901938) .zero .zero .zero .zero (.leaf 25769803781)
  (.leaf 34359738396) .zero) (.node .zero .zero .zero (.leaf 21474836524) (.leaf 12884901889)
  .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf
  21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf 47244640266) (.leaf
  55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642) (.leaf 90194313236)
  (.leaf 98784247830) (.leaf 68719476753)) (.node (.leaf 21474836484) (.leaf 12884901898) (.leaf
  18446744069414584331) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836484)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  68719476747) (.leaf 68719476747) (.leaf 47244640266) (.leaf 73014444048) (.leaf
  18446744069414584323)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  (.leaf 68719476747))) (.node (.node (.leaf 34359738373) .zero .zero .zero .zero .zero .zero
  .zero) .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296)) (.node (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf 47244640266)
  .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero .zero)
  (.node (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero (.leaf
  4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero .zero .zero
  .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 8589934592) (.leaf 42949672963) (.leaf 17179869187) (.leaf
  8589934592) (.leaf 47244640259) (.leaf 21474836483) (.leaf 8589934592) (.leaf 42949672963))
  (.node (.leaf 8589934597) (.leaf 8589934592) (.leaf 47244640259) (.leaf 8589934596) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 42949672976) (.leaf 8589934592))) (.node (.node (.leaf
  47244640259) (.leaf 73014444035) (.leaf 8589934592) (.leaf 68719476739) (.leaf 8589934603)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 8589934609)) (.node (.leaf 8589934592) (.leaf
  17179869187) (.leaf 21474836496) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825)
  (.leaf 8589934592) (.leaf 73014444035)) (.node (.leaf 17179869206) (.leaf 8589934592) (.leaf
  17179869187) (.leaf 98784247824) .zero .zero .zero .zero) .zero .zero .zero .zero .zero) .zero
  (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 9223372058329612288))
  (.node (.leaf 180388626442) (.leaf 17179869183) (.leaf 8589934592) (.leaf 8589934604) (.leaf
  42949673002) (.leaf 47244640256) (.leaf 68719476742) (.leaf 47244640280)) (.node (.leaf
  18446744069414584350) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 25769803779) (.leaf 77309411330)
  (.leaf 128849018883)) (.node (.leaf 154618822672) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  15032385540) (.leaf 8589934616) (.leaf 18446744069414584356)) (.node (.leaf 45097156625) (.leaf
  9223372105574252556) (.leaf 77309411339) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  9223372114164187135)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 17179869183) (.leaf 42949672960) (.leaf 12884901888) (.leaf
  6) .zero .zero .zero .zero) .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf
  42949672965)) (.node (.leaf 17179869196) (.leaf 77309411339) (.leaf 68719476747) (.leaf
  73014444068) (.leaf 180388626442) .zero .zero .zero) .zero .zero .zero)) (.node (.node (.node
  .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154))
  (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986)
  (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] def shard16Out : WSlab :=
  (shard16In.patchWords [(52, 172), (318, 74), (332, 978), (333, 30), (369, 37), (495,
  8589934614), (496, 68719476741), (572, 12884901887), (573, 18446744069414584325), (581,
  17179869254), (582, 11), (584, 12884901946), (589, 34359738373), (596, 21474836544), (754,
  12884901892), (757, 12884901893), (760, 21474836482), (763, 17179869186), (765, 68719476739),
  (766, 12884901898), (769, 12884901905), (911, 18446744069414584320), (912,
  18446744073709551615), (916, 68719476778), (917, 18446744069414584344), (918,
  18446744073709551615), (919, 18446744073709551615), (920, 18446744073709551615), (936,
  18446744073709551615), (937, 9223372109869219839), (938, 10), (940, 49392123921), (941,
  18446744069414584326), (943, 45097156613), (944, 47244640298), (945, 18446744069414584350),
  (946, 51539607562), (947, 77309411339), (991, 47244640258), (992, 21474836498), (993,
  25769803787), (994, 68719476746), (995, 73014444056), (996, 128849018891)])

@[expose] def shard16Memo : UCallMemo :=
  { fnId := 196, args := shard16Args, memIn := shard16In,
    rets := shard16Rets, memOut := shard16Out }

private theorem shard16_eval :
    interpUMemo 3 bvCdclUTbl [] 87 [] (pushListRev shard16Args []) Kissat.NvCdcl.uf_196 shard16In
    =
      some (shard16Rets, shard16Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky_scan` (shard 16, `4356` IR steps). -/
theorem shard16_run :
    USlabRun kbRawMod "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard16Args shard16In shard16Rets shard16Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := []) (fnId := 196) ?_ rfl rfl shard16_eval
  intro _ h; cases h

@[expose] def shard18Args : List Nat :=
  [6584]

@[expose] def shard18Rets : List Nat := [1]

@[expose] def shard18In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node
  (.leaf 9223372036854775810) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1)
  .zero .zero (.leaf 4) (.leaf 223) .zero .zero .zero) .zero) .zero .zero .zero (.node .zero .zero
  .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node
  (.leaf 13) (.leaf 12472) .zero (.leaf 318) (.leaf 160) (.leaf 48) (.leaf 92) (.leaf 7736)))
  (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10112)
  (.leaf 11384) (.leaf 12024)) (.node (.leaf 8168) (.leaf 5) (.leaf 4) (.leaf 2) (.leaf 961)
  (.leaf 18) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688)
  (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024)
  (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112)
  (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf
  8392) (.leaf 12120) (.leaf 9792) (.leaf 54) (.leaf 8)) (.node .zero (.leaf 55) .zero (.leaf
  4294967295) (.leaf 8) .zero (.leaf 2) .zero) (.node .zero (.leaf 2) .zero .zero .zero .zero
  .zero (.leaf 1000))) (.node (.node .zero .zero (.leaf 10) (.leaf 1) (.leaf 11) (.leaf 5) (.leaf
  3) (.leaf 5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6))
  (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408) .zero
  (.leaf 12)) (.node (.leaf 12) .zero .zero (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592)
  (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf
  7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) .zero
  (.leaf 100) .zero) (.node .zero (.leaf 8657) (.leaf 1) (.leaf 43285) .zero .zero .zero .zero)
  .zero) (.node (.node .zero .zero .zero .zero .zero (.leaf 199984) .zero (.leaf 2194761777152))
  (.node (.leaf 4278255616) (.leaf 18374967954648399617) .zero .zero .zero .zero .zero .zero)
  (.node .zero .zero (.leaf 1099528404736) (.leaf 16777217) .zero .zero .zero .zero) (.node (.leaf
  72340172838076673) (.leaf 17196712193) (.leaf 8766028251136) (.leaf 2041) (.leaf 8766028251136)
  .zero (.leaf 1657) (.leaf 8761733283840)) (.node .zero (.leaf 8589934592) (.leaf 1) (.leaf
  8589934592) .zero (.leaf 1) .zero .zero) (.node (.leaf 133143986175) (.leaf
  18446744071562067985) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf 68719476758)) (.node (.leaf
  42949672965) (.leaf 3) .zero .zero .zero .zero (.leaf 17179869184) (.leaf 2)) (.node (.leaf
  12884901888) .zero (.leaf 1) .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368))))
  (.node (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887) (.leaf
  18446744073709551615) (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf 17179869186)
  (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744069414584331) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero
  (.leaf 4294967296) (.leaf 3) .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf
  18446744069414584330) (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738444) (.leaf 34359738452) (.leaf 4294967349)) (.node (.leaf 21474836538) .zero .zero
  .zero .zero (.leaf 25769803781) (.leaf 25769803804) .zero) (.node .zero .zero .zero (.leaf
  4294967340) (.leaf 4294967360) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296)
  (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 68719476753)) (.node (.leaf 21474836484) (.leaf
  12884901898) (.leaf 18446744069414584331) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  21474836484)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 68719476747) (.leaf 68719476747) (.leaf 47244640266) (.leaf
  73014444048) (.leaf 18446744069414584323)) (.node (.leaf 18446744073709551615) .zero .zero .zero
  .zero .zero .zero (.leaf 68719476747))) (.node (.node (.leaf 34359738373) .zero .zero .zero
  .zero .zero .zero .zero) .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf
  4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672) (.leaf 47244640266) .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf
  4602678819172646912) .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf
  4604930618986332160) .zero .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero
  .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 21474836480)) (.node .zero .zero
  (.leaf 5564007421553296200) (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408)
  .zero (.leaf 500) .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  8589934592) (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf 12884901891)
  (.leaf 47244640261) (.leaf 8589934592) (.leaf 8589934595)) (.node (.leaf 42949672965) (.leaf
  8589934592) (.leaf 8589934595) (.leaf 17179869195) (.leaf 8589934592) (.leaf 42949672963) (.leaf
  68719476739) (.leaf 8589934592))) (.node (.node (.leaf 47244640259) (.leaf 73014444035) (.leaf
  8589934592) (.leaf 47244640259) (.leaf 68719476738) (.leaf 8589934592) (.leaf 42949672963)
  (.leaf 73014444034)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf 21474836496) (.leaf
  8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035))
  (.node (.leaf 17179869206) (.leaf 8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero) .zero (.node .zero (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 18446744069414584320)) (.node (.leaf 18446744073709551615) (.leaf
  21474836479) (.leaf 8589934592) (.leaf 68719476778) (.leaf 18446744069414584344) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 128849018883) (.leaf 154618822672)
  (.leaf 77309411330)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744071562067972) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 9223372109869219839) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 15032385553) (.leaf 8589934598) (.leaf 18446744069414584332) (.leaf
  18446744071562067973)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  51539607562) (.leaf 77309411339) (.leaf 154618822667)) (.node (.leaf 180388626442) (.leaf
  103079215114) (.leaf 25769803787) (.leaf 128849018891) (.leaf 10) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 17179869183) (.leaf
  42949672960) (.leaf 12884901888) (.leaf 6) .zero .zero .zero .zero) .zero (.node .zero .zero
  .zero .zero .zero .zero .zero (.leaf 8589934597)) (.node (.leaf 47244640268) (.leaf 77309411330)
  (.leaf 68719476746) (.leaf 73014444056) (.leaf 128849018891) .zero .zero .zero) .zero .zero
  .zero)) (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776)
  (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944)
  (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf
  3251654099987341369) (.leaf 3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf
  3467834579052011570) (.leaf 3616707405480668426) (.leaf 4119984638284935200) (.leaf
  3677804960540601632) (.leaf 3467826899650686240) (.leaf 3616721592175833866) (.leaf
  734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard18Out : WSlab :=
  (shard18In.patchWords [(25, 2), (27, 4536524183238306033), (29, 4607182328728024861), (329, 4),
  (330, 3), (331, 1), (335, 2), (353, 1), (354, 2), (355, 1), (369, 53), (374, 3), (387, 11),
  (388, 8), (389, 1), (390, 6), (391, 9), (402, 4584391475231203080), (403, 4606909473368055560),
  (404, 4532020583610935537), (405, 4607182328728024861), (410, 1), (453, 3), (454, 5), (455,
  2194728288256), (456, 33488896), (466, 280375481859840), (481, 0), (483, 4294967296), (488,
  18446744073709551615), (490, 9223372114164187135), (496, 47244640261), (509, 73014444043), (510,
  4294967295), (530, 8589934597), (531, 8), (537, 34359738370), (544, 51539607551), (549,
  18446744073709551615), (555, 18446744073709551615), (556, 8589934591), (558, 25769803776), (559,
  7), (560, 34359738368), (562, 9), (590, 30064771100), (596, 8589934656), (603, 4294967297),
  (604, 8589934594), (605, 12884901893), (606, 17179869192), (627, 8589934593), (628,
  34359738373), (629, 47244640264), (928, 18446744071562067985), (943, 9223372086246899717)])

@[expose] def shard18Memo : UCallMemo :=
  { fnId := 181, args := shard18Args, memIn := shard18In,
    rets := shard18Rets, memOut := shard18Out }

private theorem shard18_eval :
    interpUMemo 3 bvCdclUTbl [] 153 [] (pushListRev shard18Args []) Kissat.NvCdcl.uf_181 shard18In
    =
      some (shard18Rets, shard18Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_analyze` (shard 18, `5811` IR steps). -/
theorem shard18_run :
    USlabRun kbRawMod "kissat_analyze" [i64] [i64]
      shard18Args shard18In shard18Rets shard18Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := []) (fnId := 181) ?_ rfl rfl shard18_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
