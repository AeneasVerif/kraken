/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard04
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard05
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard07
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard02
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard08: 17812 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_preprocess` (13183) + `kissat_lucky_scan` (4629)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] noncomputable def shard15Args : List Nat :=
  [6584]

@[expose] noncomputable def shard15Rets : List Nat := [1]

@[expose] noncomputable def shard15In : WSlab :=
shard3Out

@[expose] noncomputable def shard15Out : WSlab :=
shard14Out

@[expose] noncomputable def shard15Memo : UCallMemo :=
  { fnId := 413, args := shard15Args, memIn := shard15In,
    rets := shard15Rets, memOut := shard15Out }

private theorem shard15_eval :
    interpUMemo 3 bvCdclUTbl [shard7Memo, shard8Memo, shard9Memo, shard14Memo] 348 []
      (pushListRev shard15Args []) Kissat.NvCdcl.uf_413 shard15In =
      some (shard15Rets, shard15Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 15, `13183` IR steps). -/
theorem shard15_run :
    USlabRun kbRawMod "kissat_preprocess" [i64] [i64]
      shard15Args shard15In shard15Rets shard15Out :=
by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard7Memo, shard8Memo, shard9Memo, shard14Memo])
    (fnId := 413) ?_ (by t_kernel_rfl) (by t_kernel_rfl) shard15_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · cases hsig; exact shard7_run
  · cases hsig; exact shard8_run
  · cases hsig; exact shard9_run
  · cases hsig; exact shard14_run

@[expose] noncomputable def shard16Args : List Nat :=
  [6584, 1, 1]

@[expose] noncomputable def shard16Rets : List Nat := [0]

@[expose] noncomputable def shard16In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf
  4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero (.leaf 1)) (.node (.leaf
  1125917086711809) .zero .zero .zero (.leaf 158) .zero .zero .zero) .zero) .zero .zero .zero
  (.node .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero
  (.leaf 12)) (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 56)
  (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728)
  (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) .zero .zero .zero (.leaf 986)
  (.leaf 36) .zero .zero) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688)
  (.leaf 8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf
  8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392)
  (.leaf 12128) (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 19) .zero (.leaf 4294967295)
  (.leaf 8) .zero (.leaf 2) .zero) (.node (.leaf 1) (.leaf 2) .zero .zero .zero .zero .zero (.leaf
  1000))) (.node (.node .zero .zero (.leaf 1) (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 5))
  (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf
  1) .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node
  (.leaf 12) .zero (.leaf 4) (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616))
  (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872)
  (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero (.leaf 10048) .zero (.leaf 100) .zero)
  (.node .zero (.leaf 8657) (.leaf 1) (.leaf 43285) .zero .zero .zero .zero) .zero) (.node (.node
  .zero .zero .zero .zero .zero (.leaf 32) .zero .zero) (.node .zero (.leaf 18374967954648334336)
  .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf 16777216) .zero .zero .zero
  .zero) (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf 4917737553920) (.leaf 1145)
  (.leaf 4917737553920) .zero (.leaf 1145) (.leaf 4913442586624)) .zero (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  17179869187)) (.node (.leaf 42949672977) (.leaf 11) .zero .zero .zero .zero .zero (.leaf 1))
  (.node (.leaf 12884901888) .zero (.leaf 2) .zero .zero (.leaf 68719476758) (.leaf 23) (.leaf
  34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero .zero .zero) (.node (.leaf
  18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887) (.leaf
  18446744073709551615) (.leaf 18446744069414584325) (.leaf 18446744073709551615) (.leaf
  17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) (.leaf 21474836480) .zero .zero
  (.leaf 1) .zero) (.node .zero .zero .zero .zero (.leaf 17179869183) (.leaf 18446744069414584324)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf 36)
  (.leaf 34359738379) (.leaf 12884901890)) (.node (.leaf 12884901938) .zero .zero .zero .zero
  (.leaf 25769803781) (.leaf 34359738396) .zero) (.node .zero .zero .zero (.leaf 21474836524)
  (.leaf 12884901941) .zero .zero .zero) (.node .zero .zero .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 17179869201)) (.node (.leaf 68719476741) (.leaf
  73014444048) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  21474836484)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 68719476747) (.leaf 68719476747) (.leaf 47244640266) (.leaf
  73014444048) (.leaf 18446744069414584323)) (.node (.leaf 21474836479) .zero .zero .zero .zero
  .zero .zero (.leaf 68719476747))) (.node (.node (.leaf 34359738373) (.leaf 11) .zero .zero .zero
  .zero .zero .zero) .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296))
  (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf
  47244640266) .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912)
  .zero .zero) (.node (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero
  .zero (.leaf 4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero
  .zero (.leaf 10) .zero .zero (.leaf 21474836480)) .zero .zero (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 8589934592))
  (.node (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf 47244640259) (.leaf
  21474836483) (.leaf 8589934592) (.leaf 42949672963) (.leaf 8589934597))) (.node (.node (.leaf
  8589934592) (.leaf 47244640259) (.leaf 8589934596) (.leaf 8589934592) (.leaf 12884901891) (.leaf
  42949672976) (.leaf 8589934592) (.leaf 47244640259)) (.node (.leaf 73014444035) (.leaf
  8589934592) (.leaf 68719476739) (.leaf 8589934603) (.leaf 8589934592) (.leaf 42949672963) (.leaf
  8589934609) (.leaf 8589934592)) (.node (.leaf 17179869187) (.leaf 21474836496) (.leaf 8589934592)
  (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035) (.leaf
  17179869206)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero .zero
  .zero .zero) .zero .zero .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf
  18446744069414584320) (.leaf 49392123920) (.leaf 12884901906) (.leaf 8589934592) (.leaf
  8589934604) (.leaf 42949673002)) (.node (.leaf 47244640256) (.leaf 68719476742) (.leaf
  47244640280) (.leaf 18446744069414584350) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  25769803779) (.leaf 77309411330) (.leaf 128849018883) (.leaf 154618822672) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 15032385540) (.leaf 8589934616) (.leaf 18446744069414584356)
  (.leaf 45097156625) (.leaf 9223372058329612300) (.leaf 180388626442) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero) .zero .zero (.node (.leaf
  42949672965) (.leaf 17179869196) (.leaf 77309411339) (.leaf 68719476747) (.leaf 73014444068)
  (.leaf 180388626442) .zero .zero) .zero .zero .zero)) (.node (.node (.node .zero .zero .zero
  .zero .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf
  3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf
  3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] noncomputable def shard16Out : WSlab :=
  (shard16In.patchWords [(52, 188), (318, 78), (332, 978), (333, 30), (369, 41), (495,
  21474836482), (496, 42949672976), (572, 12884901887), (573, 18446744069414584325), (581,
  17179869258), (582, 11), (583, 12884901944), (584, 12884901950), (589, 34359738373), (596,
  21474836548), (761, 12884901892), (764, 12884901893), (767, 21474836482), (770, 17179869186),
  (772, 68719476739), (773, 12884901898), (776, 12884901905), (915, 18446744073709551615), (916,
  17179869183), (919, 68719476778), (920, 18446744069414584344), (921, 18446744073709551615), (922,
  18446744073709551615), (923, 18446744073709551615), (939, 18446744073709551615), (940,
  18446744073709551615), (941, 18446744073709551615), (942, 45097156624), (943,
  18446744069414584320), (945, 49392123921), (946, 18446744069414584326), (948, 45097156613), (949,
  47244640298), (950, 18446744069414584350), (951, 51539607562), (952, 77309411339), (992,
  47244640258), (993, 21474836498), (994, 25769803787), (995, 68719476746), (996, 73014444056),
  (997, 128849018891)])

@[expose] noncomputable def shard16Memo : UCallMemo :=
  { fnId := 204, args := shard16Args, memIn := shard16In,
    rets := shard16Rets, memOut := shard16Out }

private theorem shard16_eval :
    interpUMemo 3 bvCdclUTbl [] 98 []
      (pushListRev shard16Args []) Kissat.NvCdcl.uf_204 shard16In =
      some (shard16Rets, shard16Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky_scan` (shard 16, `4629` IR steps). -/
theorem shard16_run :
    USlabRun kbRawMod "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard16Args shard16In shard16Rets shard16Out :=
  USlabRun.of_interpUMemo_nil bvCdclUTbl_compiles (fnId := 204)
    (by t_kernel_rfl) (by t_kernel_rfl) shard16_eval

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
