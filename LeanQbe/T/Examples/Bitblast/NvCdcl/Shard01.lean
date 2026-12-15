/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard01: 3788 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_parse_clause` (2147) + `kissat_parse_clause` (1641)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] noncomputable def shard1Args : List Nat :=
  [6584, 12472]

@[expose] noncomputable def shard1Rets : List Nat := [1]

@[expose] noncomputable def shard1In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf
  4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12348) (.leaf 13)
  (.leaf 310) (.leaf 156) .zero (.leaf 1) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf 7944)
  (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node (.leaf
  8168) .zero .zero .zero (.leaf 1024) (.leaf 4294967295) .zero .zero) (.node (.leaf 8224) (.leaf
  8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336) .zero (.leaf 4607182418800017408))
  (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1))
  (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf
  7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128) (.leaf 9792) (.leaf 52) (.leaf 8))
  (.node .zero .zero .zero (.leaf 4294967295) .zero .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 1000))) (.node (.node .zero .zero .zero (.leaf 4294967295) (.leaf
  4294967295) (.leaf 4294967295) .zero .zero) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000)
  .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408) .zero (.leaf
  4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero .zero (.leaf 7888) (.leaf 7784)
  (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf
  9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336)
  .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 2000)
  .zero (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero .zero .zero (.node (.leaf
  72340172838076673) (.leaf 17196712193) .zero .zero .zero .zero .zero .zero) .zero (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero .zero)
  (.node .zero (.leaf 11) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero
  .zero .zero (.leaf 34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero
  .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 17179869186) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero .zero) .zero (.node .zero .zero
  .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero .zero) .zero .zero (.node
  .zero .zero .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078)
  (.leaf 38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf
  73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830) .zero) .zero .zero
  .zero) .zero (.node .zero .zero .zero .zero .zero (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) .zero .zero) .zero .zero .zero .zero) (.node (.node (.node .zero .zero
  .zero .zero .zero .zero (.leaf 3539941931408715776) (.leaf 2319966279881007154)) (.node (.leaf
  3615557277663502387) (.leaf 3467831280516934944) (.leaf 2321078062128574986) (.leaf
  3903811855955659312) (.leaf 2321078057832165408) (.leaf 3251654099987341369) (.leaf
  3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf 3467834579052011570) (.leaf
  3616707405480668426) (.leaf 4119984638284935200) (.leaf 3677804960540601632) (.leaf
  3467826899650686240) (.leaf 3616721592175833866) (.leaf 734122139204595744) .zero) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero) } :
  WSlab)

@[expose] noncomputable def shard1Out : WSlab :=
  (shard1In.patchWords [(313, 12357), (314, 0), (317, 6), (318, 5), (372, 1), (387, 1), (388, 5),
  (389, 5), (390, 3), (391, 3), (410, 3), (474, 4917737553920), (475, 1081), (476, 4642859646976),
  (509, 17179869187), (510, 10), (545, 18446744069414584321), (546, 12884901887), (551,
  12884901887), (552, 18446744069414584325), (558, 4294967296), (559, 2), (560, 12884901888), (582,
  8589934593), (583, 8589934595), (677, 4602678819172646912), (680, 4604180019048437078), (724, 4),
  (727, 12884901888), (759, 8589934592), (760, 12884901891), (761, 42949672964), (914,
  17179869184), (915, 12884901888)])

@[expose] noncomputable def shard1Memo : UCallMemo :=
  { fnId := 127, args := shard1Args, memIn := shard1In,
    rets := shard1Rets, memOut := shard1Out }

private theorem shard1_eval :
    interpUMemo 3 bvCdclUTbl [] 48 []
      (pushListRev shard1Args []) Kissat.NvCdcl.uf_127 shard1In =
      some (shard1Rets, shard1Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_clause` (shard 1, `2147` IR steps). -/
theorem shard1_run :
    USlabRun kbRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard1Args shard1In shard1Rets shard1Out :=
  USlabRun.of_interpUMemo_nil bvCdclUTbl_compiles (fnId := 127)
    (by t_kernel_rfl) (by t_kernel_rfl) shard1_eval

@[expose] noncomputable def shard2Args : List Nat :=
  [6584, 12472]

@[expose] noncomputable def shard2Rets : List Nat := [1]

@[expose] noncomputable def shard2In : WSlab :=
  ({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero)
  (.node (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf
  4) (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775808) .zero .zero .zero .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero .zero
  .zero) .zero .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero .zero (.leaf 12)) (.node (.leaf 13) (.leaf 12424) .zero
  (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 41) (.leaf 7736))) (.node (.node (.leaf 7808) (.leaf
  7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168) (.leaf 11408) (.leaf 12032)) (.node
  (.leaf 8168) .zero .zero .zero (.leaf 1024) (.leaf 4294967295) .zero .zero) (.node (.leaf 8224)
  (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf 8336) .zero (.leaf
  4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf 1048576) (.leaf 1024)
  (.leaf 1) (.leaf 1)) (.node .zero .zero .zero .zero (.leaf 8112) (.leaf 8448) (.leaf 8504) (.leaf
  8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392) (.leaf 12128) (.leaf 9792)
  (.leaf 52) (.leaf 8)) (.node .zero (.leaf 8) .zero (.leaf 4294967295) (.leaf 8) .zero .zero
  .zero) (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 1000))) (.node (.node .zero .zero
  .zero (.leaf 1) (.leaf 8) (.leaf 8) (.leaf 4) (.leaf 4)) (.node .zero .zero (.leaf 1000) .zero
  (.leaf 1000) .zero (.leaf 2) (.leaf 6)) (.node .zero (.leaf 1) .zero (.leaf 4607182418800017408)
  .zero (.leaf 4607182418800017408) .zero (.leaf 12)) (.node (.leaf 12) .zero (.leaf 4) (.leaf
  7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112)
  (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero
  .zero (.leaf 12336) .zero (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node
  .zero (.leaf 2000) .zero (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero .zero .zero
  (.node (.leaf 72340172838076673) (.leaf 17196712193) (.leaf 4917737553920) (.leaf 1145) (.leaf
  4917737553920) .zero (.leaf 1145) .zero) .zero (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero) (.node .zero (.leaf 11) .zero
  .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 42949672962) (.leaf
  17) (.leaf 34359738368)))) (.node (.node .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 21474836480) .zero .zero .zero .zero
  .zero .zero) (.node (.leaf 18446744073709551615) (.leaf 18446744069414584321) (.leaf 12884901887)
  (.leaf 18446744073709551615) (.leaf 18446744069414584325) (.leaf 18446744073709551615) (.leaf
  17179869186) (.leaf 12884901887)) (.node (.leaf 18446744069414584325) (.leaf 38654705663) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  4294967296) (.leaf 2)) (.node (.leaf 12884901888) .zero (.leaf 4) .zero .zero .zero .zero .zero)
  (.node .zero .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf 34359738397) (.leaf
  34359738373) (.leaf 17179869205)) (.node (.leaf 17179869197) .zero .zero .zero .zero (.leaf
  17179869209) (.leaf 17179869221) .zero) .zero (.node .zero .zero .zero (.leaf 4294967296) (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) .zero) .zero .zero .zero) (.node .zero .zero .zero .zero
  (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero .zero) (.node (.leaf
  4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero .zero .zero) .zero
  .zero) (.node .zero .zero (.node .zero .zero .zero .zero (.leaf 8) .zero .zero (.leaf
  17179869184)) .zero .zero (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node .zero
  .zero .zero .zero .zero .zero .zero (.leaf 8589934592)) (.node (.leaf 12884901891) (.leaf
  42949672964) (.leaf 8589934592) (.leaf 12884901891) (.leaf 47244640261) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 42949672965))) (.node (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf
  47244640260) (.leaf 8589934592) (.leaf 12884901891) (.leaf 68719476746) (.leaf 8589934592) (.leaf
  12884901891)) (.node (.leaf 73014444043) (.leaf 8589934592) (.leaf 8589934595) (.leaf
  68719476747) (.leaf 8589934592) (.leaf 8589934595) (.leaf 73014444042) .zero) .zero .zero .zero
  .zero .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf 18446744069414584320)
  (.leaf 18446744073709551615) (.leaf 21474836479) (.leaf 21474836480) (.leaf 42949672966) (.leaf
  47244640280)) (.node (.leaf 12884901918) (.leaf 8589934598) (.leaf 18446744069414584332) (.leaf
  18446744073709551615) (.leaf 17179869183) (.leaf 8589934592) (.leaf 12884901906) (.leaf
  8589934616)) (.node (.leaf 21474836522) (.leaf 17179869196) (.leaf 47244640274) (.leaf
  42949672996) (.leaf 12884901930) (.leaf 8589934622) (.leaf 36) .zero) .zero .zero .zero) .zero)
  (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776) (.leaf
  2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944) (.leaf
  2321078062128574986) (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf
  3251654099987341369) (.leaf 3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf
  3467834579052011570) (.leaf 3616707405480668426) (.leaf 4119984638284935200) (.leaf
  3677804960540601632) (.leaf 3467826899650686240) (.leaf 3616721592175833866) (.leaf
  734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] noncomputable def shard2Out : WSlab :=
  (shard2In.patchWords [(313, 12434), (317, 54), (318, 43), (369, 6), (372, 9), (388, 11), (389,
  11), (390, 5), (391, 5), (410, 5), (479, 4642859646976), (509, 68719476741), (510, 22), (549,
  38654705663), (555, 18446744069414584331), (563, 21474836480), (584, 25769803789), (595,
  8589934633), (686, 4605380978949069210), (724, 9), (727, 21474836480), (783, 8589934592), (784,
  21474836483), (785, 94489280528), (922, 68719476748), (923, 18446744069414584368), (934,
  21474836516), (935, 48)])

@[expose] noncomputable def shard2Memo : UCallMemo :=
  { fnId := 127, args := shard2Args, memIn := shard2In,
    rets := shard2Rets, memOut := shard2Out }

private theorem shard2_eval :
    interpUMemo 3 bvCdclUTbl [] 48 []
      (pushListRev shard2Args []) Kissat.NvCdcl.uf_127 shard2In =
      some (shard2Rets, shard2Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_clause` (shard 2, `1641` IR steps). -/
theorem shard2_run :
    USlabRun kbRawMod "kissat_parse_clause" [i64, i64] [i64]
      shard2Args shard2In shard2Rets shard2Out :=
  USlabRun.of_interpUMemo_nil bvCdclUTbl_compiles (fnId := 127)
    (by t_kernel_rfl) (by t_kernel_rfl) shard2_eval

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
