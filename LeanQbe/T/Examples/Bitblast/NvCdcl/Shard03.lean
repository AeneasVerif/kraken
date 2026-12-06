/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard01
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard02
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard03: 13065 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_parse_dimacs_body_impl` (13062) +
`kissat_parse_dimacs_body` (3)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard5Args : List Nat :=
  [6584, 12472]

@[expose] def shard5Rets : List Nat := [1]

@[expose] def shard5In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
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
  (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304)
  (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero
  (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 2000) .zero
  (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero .zero .zero (.node (.leaf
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
  .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero .zero) .zero .zero (.node .zero
  .zero .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf
  73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830) .zero) .zero .zero .zero)
  .zero (.node .zero .zero .zero .zero .zero (.node (.leaf 18446744073709551615) (.leaf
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

@[expose] def shard5Out : WSlab :=
(shard5In.patchWords [(313, 12472), (314, 0), (317, 72), (318, 49), (372, 12), (386, 1), (387, 1),
  (388, 8), (389, 8), (390, 4), (391, 5), (410, 4), (457, 18374967954648334336), (467, 16777216),
  (474, 4917737553920), (475, 1145), (476, 4917737553920), (478, 1145), (479, 4913442586624), (495,
  22), (509, 68719476758), (510, 23), (545, 18446744069414584321), (546, 12884901887), (548,
  18446744069414584325), (551, 12884901887), (552, 18446744069414584325), (553, 38654705663), (558,
  4294967296), (559, 2), (560, 12884901888), (562, 4), (563, 21474836480), (581, 34359738389), (582,
  34359738369), (583, 34359738405), (584, 34359738377), (589, 17179869201), (590, 17179869213),
  (595, 17179869217), (596, 17179869229), (615, 21474836483), (616, 8589934602), (617, 68719476747),
  (618, 73014444036), (677, 4602678819172646912), (680, 4604180019048437078), (683,
  4604930618986332160), (686, 4605380978949069210), (724, 10), (727, 21474836480), (759,
  8589934592), (760, 12884901891), (761, 42949672964), (762, 8589934592), (763, 12884901891), (764,
  47244640261), (765, 8589934592), (766, 8589934595), (767, 42949672965), (768, 8589934592), (769,
  8589934595), (770, 47244640260), (771, 8589934592), (772, 12884901891), (773, 68719476746), (774,
  8589934592), (775, 12884901891), (776, 73014444043), (777, 8589934592), (778, 8589934595), (779,
  68719476747), (780, 8589934592), (781, 8589934595), (782, 73014444042), (783, 8589934592), (784,
  21474836483), (785, 94489280528), (786, 8589934592), (787, 21474836483), (788, 98784247825), (789,
  8589934592), (790, 17179869187), (791, 94489280529), (792, 8589934592), (793, 17179869187), (794,
  98784247824), (914, 17179869184), (915, 21474836480), (916, 42949672966), (917, 47244640280),
  (918, 12884901918), (919, 8589934598), (920, 68719476748), (921, 73014444080), (922, 12884901942),
  (923, 8589934616), (924, 21474836522), (925, 17179869196), (926, 47244640274), (927, 42949672996),
  (928, 12884901930), (929, 8589934622), (930, 21474836516), (931, 17179869232), (932, 12884901954),
  (933, 8589934592), (934, 73014444050), (935, 68719476796), (936, 21474836546), (937, 17179869238),
  (938, 73014444092), (939, 68719476796), (940, 21474836546), (941, 17179869238), (942, 60)])

@[expose] def shard5Memo : UCallMemo :=
  { fnId := 129, args := shard5Args, memIn := shard5In,
    rets := shard5Rets, memOut := shard5Out }

private theorem shard5_eval :
    interpUMemo 4 bvCdclUTbl [shard1Memo, shard2Memo, shard3Memo, shard4Memo] 240 []
      (pushListRev shard5Args []) Kissat.NvCdcl.uf_129 shard5In =
      some (shard5Rets, shard5Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_dimacs_body_impl` (shard 5, `13062` IR steps). -/
theorem shard5_run :
    USlabRun kbRawMod "kissat_parse_dimacs_body_impl" [i64, i64] [i64]
      shard5Args shard5In shard5Rets shard5Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [shard1Memo, shard2Memo, shard3Memo,
    shard4Memo])
    (fnId := 129) ?_ rfl rfl shard5_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · cases hsig; exact shard1_run
  · cases hsig; exact shard2_run
  · cases hsig; exact shard3_run
  · cases hsig; exact shard4_run

@[expose] def shard6Args : List Nat :=
  [6584, 12472]

@[expose] def shard6Rets : List Nat := [1]

@[expose] def shard6In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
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
  (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112) (.leaf 9208) (.leaf 9304)
  (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero (.leaf 12336) .zero
  (.leaf 10048) (.leaf 11400714819323198488) (.leaf 100) .zero) (.node .zero (.leaf 2000) .zero
  (.leaf 5000) .zero .zero .zero .zero) .zero) (.node .zero .zero .zero (.node (.leaf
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
  .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero .zero) .zero .zero (.node .zero
  .zero .zero (.leaf 4294967296) (.leaf 12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf
  38654705672)) (.node (.leaf 47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf
  73014444048) (.leaf 81604378642) (.leaf 90194313236) (.leaf 98784247830) .zero) .zero .zero .zero)
  .zero (.node .zero .zero .zero .zero .zero (.node (.leaf 18446744073709551615) (.leaf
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

@[expose] def shard6Out : WSlab :=
(shard6In.patchWords [(313, 12472), (314, 0), (317, 72), (318, 49), (372, 12), (386, 1), (387, 1),
  (388, 8), (389, 8), (390, 4), (391, 5), (410, 4), (457, 18374967954648334336), (467, 16777216),
  (474, 4917737553920), (475, 1145), (476, 4917737553920), (478, 1145), (479, 4913442586624), (495,
  22), (509, 68719476758), (510, 23), (545, 18446744069414584321), (546, 12884901887), (548,
  18446744069414584325), (551, 12884901887), (552, 18446744069414584325), (553, 38654705663), (558,
  4294967296), (559, 2), (560, 12884901888), (562, 4), (563, 21474836480), (581, 34359738389), (582,
  34359738369), (583, 34359738405), (584, 34359738377), (589, 17179869201), (590, 17179869213),
  (595, 17179869217), (596, 17179869229), (615, 21474836483), (616, 8589934602), (617, 68719476747),
  (618, 73014444036), (677, 4602678819172646912), (680, 4604180019048437078), (683,
  4604930618986332160), (686, 4605380978949069210), (724, 10), (727, 21474836480), (759,
  8589934592), (760, 12884901891), (761, 42949672964), (762, 8589934592), (763, 12884901891), (764,
  47244640261), (765, 8589934592), (766, 8589934595), (767, 42949672965), (768, 8589934592), (769,
  8589934595), (770, 47244640260), (771, 8589934592), (772, 12884901891), (773, 68719476746), (774,
  8589934592), (775, 12884901891), (776, 73014444043), (777, 8589934592), (778, 8589934595), (779,
  68719476747), (780, 8589934592), (781, 8589934595), (782, 73014444042), (783, 8589934592), (784,
  21474836483), (785, 94489280528), (786, 8589934592), (787, 21474836483), (788, 98784247825), (789,
  8589934592), (790, 17179869187), (791, 94489280529), (792, 8589934592), (793, 17179869187), (794,
  98784247824), (914, 17179869184), (915, 21474836480), (916, 42949672966), (917, 47244640280),
  (918, 12884901918), (919, 8589934598), (920, 68719476748), (921, 73014444080), (922, 12884901942),
  (923, 8589934616), (924, 21474836522), (925, 17179869196), (926, 47244640274), (927, 42949672996),
  (928, 12884901930), (929, 8589934622), (930, 21474836516), (931, 17179869232), (932, 12884901954),
  (933, 8589934592), (934, 73014444050), (935, 68719476796), (936, 21474836546), (937, 17179869238),
  (938, 73014444092), (939, 68719476796), (940, 21474836546), (941, 17179869238), (942, 60)])

@[expose] def shard6Memo : UCallMemo :=
  { fnId := 130, args := shard6Args, memIn := shard6In,
    rets := shard6Rets, memOut := shard6Out }

private theorem shard6_eval :
    interpUMemo 4 bvCdclUTbl [shard5Memo] 241 []
      (pushListRev shard6Args []) Kissat.NvCdcl.uf_130 shard6In =
      some (shard6Rets, shard6Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_dimacs_body` (shard 6, `3` IR steps). -/
theorem shard6_run :
    USlabRun kbRawMod "kissat_parse_dimacs_body" [i64, i64] [i64]
      shard6Args shard6In shard6Rets shard6Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [shard5Memo])
    (fnId := 130) ?_ rfl rfl shard6_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; cases hsig; exact shard5_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
