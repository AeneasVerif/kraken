/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard05: 8032 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_scale_delta_probe` (4016) + `kissat_scale_delta_probe`
(4016) (`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard8Args : List Nat :=
  [6584, 100]

@[expose] def shard8Rets : List Nat := [8657]

@[expose] def shard8In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node
  (.leaf 9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero (.node .zero .zero .zero .zero (.leaf 116) .zero .zero .zero) .zero) .zero .zero
  .zero (.node .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf 318) (.leaf 160) (.leaf 48)
  (.leaf 109) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056)
  (.leaf 8728) (.leaf 10112) (.leaf 11384) (.leaf 12024)) (.node (.leaf 8168) (.leaf 1) (.leaf 1)
  .zero (.leaf 994) (.leaf 4294967295) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496)
  (.leaf 7824) (.leaf 9688) (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13)
  .zero .zero (.leaf 1024) (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero
  .zero .zero (.leaf 8112) (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf
  7856) (.leaf 9016) (.leaf 8392) (.leaf 12120) (.leaf 9792) (.leaf 54) (.leaf 8)) (.node .zero
  (.leaf 72) .zero (.leaf 4294967295) (.leaf 8) .zero (.leaf 2) .zero) (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 1000))) (.node (.node .zero .zero .zero (.leaf 1) (.leaf 11)
  (.leaf 11) (.leaf 5) (.leaf 5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf
  2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf
  4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf
  7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208)
  (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf
  12336) .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf
  2000) .zero (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero (.node .zero (.leaf
  18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf
  16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf
  8766028251136) (.leaf 2041) (.leaf 8766028251136) .zero (.leaf 2041) (.leaf 8761733283840))
  .zero (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero (.leaf 68719476758)) (.node (.leaf 47244640261) (.leaf 2) .zero
  .zero .zero .zero (.leaf 17179869184) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 1)
  .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node
  .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf
  21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf 18446744073709551615) (.leaf
  18446744069414584321) (.leaf 12884901887) (.leaf 18446744073709551615) (.leaf
  18446744069414584325) (.leaf 38654705663) (.leaf 17179869186) (.leaf 12884901887)) (.node (.leaf
  18446744069414584325) (.leaf 38654705663) (.leaf 18446744073709551615) (.leaf
  18446744069414584331) (.leaf 18446744073709551615) .zero (.leaf 4294967296) (.leaf 2)) (.node
  (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero (.leaf 4294967296) (.leaf 3)
  .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584331) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf 34359738465) (.leaf
  34359738457) (.leaf 4294967333)) (.node (.leaf 4294967305) .zero .zero .zero .zero (.leaf
  25769803793) (.leaf 25769803825) .zero) (.node .zero .zero .zero (.leaf 21474836537) (.leaf
  4294967361) .zero .zero .zero) (.node .zero (.leaf 73) .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf
  18446744069414584321) (.leaf 12884901887) (.leaf 18446744073709551615) (.leaf
  18446744069414584323)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  (.leaf 8589934593))) (.node (.node (.leaf 34359738373) .zero .zero .zero .zero .zero .zero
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
  (.node (.leaf 21474836482) (.leaf 8589934592) (.leaf 47244640259) (.leaf 17179869186) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 42949672976) (.leaf 8589934592))) (.node (.node (.leaf
  47244640259) (.leaf 73014444035) (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640272)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 73014444034)) (.node (.leaf 8589934592) (.leaf
  17179869187) (.leaf 21474836496) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825)
  (.leaf 8589934592) (.leaf 73014444035)) (.node (.leaf 17179869206) (.leaf 8589934592) (.leaf
  17179869187) (.leaf 98784247824) .zero .zero .zero .zero) .zero .zero .zero .zero .zero) .zero
  (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 18446744069414584320))
  (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 9223372114164187135) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 17179869183)) (.node (.leaf 8589934592) (.leaf 8589934604) (.leaf
  18446744069414584362) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 9223372109869219839) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 17179869183)) (.node (.leaf 8589934598) (.leaf 12884901906) (.leaf
  18446744069414584350) (.leaf 9223372058329612287) (.leaf 103079215107) (.leaf 154618822658)
  (.leaf 18446744073709551615) (.leaf 9223372062624579583)) (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 47244640255) (.leaf 47244640256) (.leaf 68719476742) (.leaf
  47244640280) (.leaf 42949672990))) (.node (.node (.leaf 47244640268) (.leaf 68719476754) (.leaf
  42949672996) (.leaf 18446744069414584362) (.leaf 18446744073709551615) (.leaf 4294967295) .zero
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

@[expose] def shard8Out : WSlab := shard8In

@[expose] def shard8Memo : UCallMemo :=
  { fnId := 27, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 3 bvCdclUTbl [] 146 [] (pushListRev shard8Args []) Kissat.NvCdcl.uf_27 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_scale_delta_probe` (shard 8, `4016` IR steps). -/
theorem shard8_run :
    USlabRun kbRawMod "kissat_scale_delta_probe" [i64, i64] [i64]
      shard8Args shard8In shard8Rets shard8Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := []) (fnId := 27) ?_ rfl rfl shard8_eval
  intro _ h; cases h

@[expose] def shard14Args : List Nat :=
  [6584, 100]

@[expose] def shard14Rets : List Nat := [8657]

@[expose] def shard14In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597)
  (.leaf 8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318)
  (.leaf 4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node
  (.leaf 9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1)
  .zero .zero (.leaf 4) (.leaf 116) .zero .zero .zero) .zero) .zero .zero .zero (.node .zero .zero
  .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node
  (.leaf 13) (.leaf 12472) .zero (.leaf 318) (.leaf 160) (.leaf 48) (.leaf 50) (.leaf 7736)))
  (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10112)
  (.leaf 11384) (.leaf 12024)) (.node (.leaf 8168) (.leaf 1) (.leaf 1) .zero (.leaf 994) (.leaf
  4294967295) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688)
  (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024)
  (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112)
  (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf
  8392) (.leaf 12120) (.leaf 9792) (.leaf 54) (.leaf 8)) (.node .zero (.leaf 13) .zero (.leaf
  4294967295) (.leaf 8) .zero (.leaf 2) .zero) (.node .zero .zero .zero .zero .zero .zero .zero
  (.leaf 1000))) (.node (.node .zero .zero .zero (.leaf 1) (.leaf 11) (.leaf 11) (.leaf 5) (.leaf
  5)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero
  (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12))
  (.node (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf
  8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760)
  (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) (.leaf
  11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 8657) (.leaf 1) (.leaf 43285) .zero
  .zero .zero .zero) .zero) (.node (.node .zero .zero .zero .zero .zero (.leaf 199984) .zero
  .zero) (.node .zero (.leaf 18374967954648334336) .zero .zero .zero .zero .zero .zero) (.node
  .zero .zero .zero (.leaf 16777216) .zero .zero .zero .zero) (.node (.leaf 72340172838076673)
  (.leaf 17196712193) (.leaf 8766028251136) (.leaf 2041) (.leaf 8766028251136) .zero (.leaf 1657)
  (.leaf 8761733283840)) (.node .zero (.leaf 4294967296) (.leaf 2) (.leaf 12884901888) .zero
  (.leaf 2) .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744071562067972) (.leaf
  18446744073709551615) .zero (.leaf 12884901910)) (.node (.leaf 68719476741) (.leaf 11) .zero
  .zero .zero .zero (.leaf 17179869184) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 1)
  .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf 34359738368)))) (.node (.node .zero (.node
  .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf
  21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf 18446744073709551615) (.leaf
  18446744069414584321) (.leaf 12884901887) (.leaf 18446744073709551615) (.leaf
  18446744069414584325) (.leaf 38654705663) (.leaf 17179869186) (.leaf 12884901887)) (.node (.leaf
  18446744069414584325) (.leaf 38654705663) (.leaf 18446744073709551615) (.leaf
  18446744069414584331) (.leaf 18446744073709551615) .zero (.leaf 4294967296) (.leaf 2)) (.node
  (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero (.leaf 4294967296) (.leaf 3)
  .zero) (.node .zero .zero .zero .zero (.leaf 73014444031) (.leaf 18446744069414584331) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf 34359738404) (.leaf
  34359738379) (.leaf 4294967299)) (.node (.leaf 4294967300) .zero .zero .zero .zero (.leaf
  25769803781) (.leaf 25769803804) .zero) (.node .zero .zero .zero (.leaf 21474836524) (.leaf
  4294967297) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf 12884901890)
  (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf 47244640266) (.leaf
  55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642) (.leaf 90194313236)
  (.leaf 98784247830) (.leaf 68719476753)) (.node (.leaf 21474836484) (.leaf 12884901898) (.leaf
  18446744069414584331) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836484)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  68719476747) (.leaf 68719476747) (.leaf 47244640266) (.leaf 73014444048) (.leaf
  18446744069414584323)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  (.leaf 68719476747))) (.node (.node (.leaf 34359738373) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero
  .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero
  (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 8589934592) (.leaf 42949672963) (.leaf 17179869187) (.leaf
  8589934592) (.leaf 47244640259) (.leaf 21474836483) (.leaf 8589934592) (.leaf 42949672963))
  (.node (.leaf 21474836482) (.leaf 8589934592) (.leaf 47244640259) (.leaf 17179869186) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 42949672976) (.leaf 8589934592))) (.node (.node (.leaf
  47244640259) (.leaf 73014444035) (.leaf 8589934592) (.leaf 8589934595) (.leaf 47244640272)
  (.leaf 8589934592) (.leaf 42949672963) (.leaf 73014444034)) (.node (.leaf 8589934592) (.leaf
  17179869187) (.leaf 21474836496) (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825)
  (.leaf 8589934592) (.leaf 73014444035)) (.node (.leaf 17179869206) (.leaf 8589934592) (.leaf
  17179869187) (.leaf 98784247824) .zero .zero .zero .zero) .zero .zero .zero .zero .zero) .zero
  (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 9223372058329612288))
  (.node (.leaf 9223372109869219839) (.leaf 15032385553) (.leaf 8589934592) (.leaf 8589934604)
  (.leaf 42949673002) (.leaf 47244640256) (.leaf 68719476742) (.leaf 47244640280)) (.node (.leaf
  18446744069414584350) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 25769803779) (.leaf 77309411330)
  (.leaf 128849018883)) (.node (.leaf 18446744073709551615) (.leaf 51539607562) (.leaf
  77309411339) (.leaf 154618822672) (.leaf 180388626442) (.leaf 15032385540) (.leaf 8589934616)
  (.leaf 18446744069414584356)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744071562067984) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 9223372114164187135)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  17179869183) (.leaf 42949672960) (.leaf 12884901888) (.leaf 6) .zero .zero .zero .zero) .zero
  (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12884901904)) (.node (.leaf 8589934616)
  (.leaf 77309411339) (.leaf 42949672976) (.leaf 73014444056) (.leaf 128849018891) .zero .zero
  .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf
  3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf
  3467831280516934944) (.leaf 2321078062128574986) (.leaf 3903811855955659312) (.leaf
  2321078057832165408) (.leaf 3251654099987341369) (.leaf 3605747366619848758) (.leaf
  734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf 3616707405480668426) (.leaf
  4119984638284935200) (.leaf 3677804960540601632) (.leaf 3467826899650686240) (.leaf
  3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero
  .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard14Out : WSlab := shard14In

@[expose] def shard14Memo : UCallMemo :=
  { fnId := 27, args := shard14Args, memIn := shard14In,
    rets := shard14Rets, memOut := shard14Out }

private theorem shard14_eval :
    interpUMemo 3 bvCdclUTbl [] 146 [] (pushListRev shard14Args []) Kissat.NvCdcl.uf_27 shard14In
    =
      some (shard14Rets, shard14Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_scale_delta_probe` (shard 14, `4016` IR steps). -/
theorem shard14_run :
    USlabRun kbRawMod "kissat_scale_delta_probe" [i64, i64] [i64]
      shard14Args shard14In shard14Rets shard14Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := []) (fnId := 27) ?_ rfl rfl shard14_eval
  intro _ h; cases h

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
