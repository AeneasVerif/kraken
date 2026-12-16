/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Input
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shards 7..12
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-! ## Shard 7 -/

@[expose] noncomputable def shard7Args : List Nat :=
  [6488, 1]

@[expose] noncomputable def shard7Rets : List Nat := [1]

@[expose] noncomputable def shard7In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero .zero .zero .zero .zero) .zero (.node (.leaf 88) .zero .zero .zero .zero .zero .zero .zero)
  .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero (.node .zero .zero .zero
  (.leaf 3) (.leaf 8) (.leaf 4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 93)
  (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf
  8552) (.leaf 9552) (.leaf 10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000)
  (.leaf 30) .zero .zero (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184)
  (.leaf 7832) .zero (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf
  7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node
  (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero (.leaf 60) .zero (.leaf 4294967295)) (.node
  (.leaf 8) .zero .zero .zero .zero (.leaf 2) .zero .zero) (.node .zero .zero .zero (.leaf 1000)
  .zero .zero .zero .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf 1000)
  .zero)) (.node (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero
  (.leaf 3) (.leaf 7704)) (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928)
  (.leaf 8040) (.leaf 8064) (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf
  10320) .zero .zero (.leaf 10320) .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf
  100) .zero .zero (.leaf 8810) .zero (.leaf 44051)) .zero .zero .zero) (.node (.node .zero .zero
  (.leaf 65793) (.leaf 4917737555065) (.leaf 1145) .zero .zero (.leaf 18446744073709551615)) (.node
  (.leaf 4294967295) (.leaf 12884901892) .zero (.leaf 4294967298) .zero (.leaf 12884901889) (.leaf
  5) .zero) (.node .zero (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero
  (.leaf 4294967295)) (.node (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593)
  (.leaf 3) .zero (.leaf 1) (.leaf 21474836479)) (.node (.leaf 18446744069414584323) (.leaf
  34359738437) (.leaf 34359738445) (.leaf 17179869193) (.leaf 17179869209) (.leaf 34359738453)
  (.leaf 53) (.leaf 4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 8589934592)
  (.leaf 12884901889) .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero .zero (.leaf
  4294967296) (.leaf 2)) (.node .zero .zero (.leaf 4602678819172646912) (.leaf 4604180019048437078)
  .zero .zero .zero .zero))) (.node (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero
  (.leaf 6)) (.node .zero .zero (.leaf 12884901888) .zero .zero .zero .zero .zero) .zero (.node
  .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero .zero
  (.leaf 8589934592) (.leaf 3) (.leaf 8589934596)) (.node (.leaf 8589934592) (.leaf 8589934595)
  (.leaf 21474836480) (.leaf 8589934592) (.leaf 3) (.leaf 12884901892) (.leaf 8589934592) (.leaf
  12884901891)) (.node (.leaf 21474836480) (.leaf 8589934592) (.leaf 4294967299) (.leaf 8589934596)
  (.leaf 8589934592) (.leaf 8589934595) (.leaf 21474836481) (.leaf 8589934592))) (.node (.node
  (.leaf 4294967299) (.leaf 12884901892) (.leaf 8589934592) (.leaf 12884901891) (.leaf 21474836481)
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero
  .zero (.node .zero .zero (.leaf 18446744069414584320) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967302)) (.node
  (.leaf 18446744069414584350) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  4294967295) (.leaf 4294967314)) (.node (.leaf 18446744069414584362) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  12884901887) (.leaf 12884901888) (.leaf 8589934604) (.leaf 12884901894)) (.node (.leaf
  8589934610) (.leaf 12884901912) (.leaf 8589934628) (.leaf 12884901918) (.leaf 42) (.leaf
  4294967308) (.leaf 36) (.leaf 4294967296)) (.node (.leaf 24) .zero .zero .zero .zero .zero .zero
  .zero) .zero (.node .zero (.leaf 4) (.leaf 17179869184) (.leaf 103079215105) (.leaf 8589934593)
  (.leaf 4294967326) (.leaf 180388626435) .zero) .zero .zero) .zero .zero .zero .zero) .zero .zero
  .zero .zero .zero .zero) } : WSlab)

@[expose] noncomputable def shard7Out : WSlab :=
  (shard7In.patchWords [(28, 1), (29, 1), (32, 1), (33, 1), (36, 1125899906842625), (306, 111),
  (321, 4294967295), (357, 78), (365, 0), (422, 1), (441, 22), (481, 34359738435), (482,
  34359738467), (483, 17179869237), (484, 17179869279), (485, 34359738449), (486, 0), (490,
  17179869186), (491, 3), (492, 12884901889), (493, 5), (496, 5), (502, 0), (503, 0), (686,
  18446744073709551615), (687, 18446744073709551615), (688, 18446744073709551615), (694,
  18446744073709551615), (695, 18446744073709551615), (696, 18446744073709551615), (708,
  4294967295), (709, 4294967302), (710, 18446744069414584350), (715, 21474836479), (716,
  8589934592), (717, 17179869190), (718, 12884901900), (719, 18446744069414584338), (720,
  18446744073709551615), (721, 18446744073709551615), (722, 4294967295), (723, 0), (724,
  4294967308), (725, 4294967320), (726, 18446744069414584356), (727, 18446744073709551615), (728,
  18446744073709551615), (729, 4294967295), (730, 4294967314), (731, 17179869226), (732,
  8589934616), (733, 17179869214), (734, 12884901924), (735, 18446744069414584362), (736,
  18446744073709551615), (737, 17179869183), (738, 12884901924), (739, 12884901900), (740,
  12884901906), (741, 12884901924), (742, 42)])

@[expose] noncomputable def shard7Memo : UCallMemo :=
  { fnId := 398, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 3 cdclUTbl [shard5Memo, shard6Memo] 247 []
      (pushListRev shard7Args []) uf_398 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_probe` (shard 7, `14365` IR steps). -/
theorem shard7_run :
    USlabRun kissatModule "kissat_probe" [i64, .bool] [i64]
      shard7Args shard7In shard7Rets shard7Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard5Memo, shard6Memo]) (fnId := 398)
    ?_ rfl rfl shard7_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hsig; exact shard5_run
  · cases hsig; exact shard6_run

/-! ## Shard 8 -/

@[expose] noncomputable def shard8Args : List Nat :=
  [6488]

@[expose] noncomputable def shard8Rets : List Nat := [1]

@[expose] noncomputable def shard8In : WSlab :=
shard1Out

@[expose] noncomputable def shard8Out : WSlab :=
shard7Out

@[expose] noncomputable def shard8Memo : UCallMemo :=
  { fnId := 413, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 3 cdclUTbl [shard3Memo, shard4Memo, shard7Memo] 257 []
      (pushListRev shard8Args []) uf_413 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_preprocess` (shard 8, `12133` IR steps). -/
theorem shard8_run :
    USlabRun kissatModule "kissat_preprocess" [i64] [i64]
      shard8Args shard8In shard8Rets shard8Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard3Memo, shard4Memo, shard7Memo]) (fnId := 413)
    ?_ rfl rfl shard8_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard3_run
  · cases hsig; exact shard4_run
  · cases hsig; exact shard7_run

/-! ## Shard 9 -/

@[expose] noncomputable def shard9Args : List Nat :=
  [6488, 1, 1]

@[expose] noncomputable def shard9Rets : List Nat := [0]

@[expose] noncomputable def shard9In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf
  1125899906842625) .zero .zero .zero) (.node (.leaf 108) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero (.node .zero .zero
  .zero (.leaf 3) (.leaf 8) (.leaf 4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf
  125) (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf
  8552) (.leaf 9552) (.leaf 10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 994)
  (.leaf 12) .zero .zero (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184)
  (.leaf 7832) .zero (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf
  7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node
  (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero (.leaf 92) .zero (.leaf 4294967295)) (.node
  (.leaf 8) .zero .zero .zero (.leaf 1) (.leaf 2) .zero .zero) (.node .zero .zero .zero (.leaf
  1000) .zero .zero .zero .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf
  1000) .zero)) (.node (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero
  (.leaf 3) (.leaf 7704)) (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928)
  (.leaf 8040) (.leaf 8064) (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf
  10320) .zero .zero (.leaf 10320) .zero) (.node (.leaf 8472) .zero (.leaf 100) .zero .zero (.leaf
  8810) (.leaf 1) (.leaf 44051)) .zero .zero (.node .zero (.leaf 22) .zero .zero .zero .zero .zero
  .zero)) (.node (.node .zero .zero (.leaf 65793) (.leaf 4917737555065) (.leaf 1145) .zero .zero
  (.leaf 18446744073709551615)) (.node (.leaf 4294967295) (.leaf 8589934593) (.leaf 5) (.leaf
  4294967296) (.leaf 2) (.leaf 12884901889) (.leaf 5) .zero) (.node .zero (.leaf
  18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero (.leaf 4294967295)) (.node
  (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3) .zero (.leaf 1)
  (.leaf 8589934591)) (.node (.leaf 18446744069414584322) (.leaf 67) (.leaf 34359738467) (.leaf
  25769803829) (.leaf 25769803889) (.leaf 34359738449) (.leaf 17179869305) (.leaf 4294967296))
  (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 17179869186) (.leaf 3) (.leaf 12884901889)
  (.leaf 5) .zero .zero) (.node (.leaf 5) .zero .zero .zero .zero .zero (.leaf 4294967296) (.leaf
  2)) (.node .zero .zero (.leaf 4602678819172646912) (.leaf 4604180019048437078) .zero .zero .zero
  .zero))) (.node (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 6)) (.node
  .zero .zero (.leaf 12884901888) .zero .zero .zero .zero .zero) .zero (.node .zero .zero .zero
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero (.leaf 8589934592) (.leaf
  17179869187) (.leaf 2)) (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 5) (.leaf 8589934592)
  (.leaf 17179869187) (.leaf 3) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf 5) (.leaf
  8589934592) (.leaf 4294967299) (.leaf 8589934596) (.leaf 8589934592) (.leaf 8589934595) (.leaf
  21474836481) (.leaf 8589934592))) (.node (.node (.leaf 4294967299) (.leaf 12884901892) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 21474836481) .zero .zero .zero) .zero .zero .zero .zero
  .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.node .zero .zero (.leaf
  18446744069414584320) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967302)
  (.leaf 17179869214) (.leaf 18446744069414584320)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  4294967295) .zero (.leaf 4294967308) (.leaf 4294967320) (.leaf 18446744069414584356) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 21474836479) (.leaf 8589934616) (.leaf 17179869214) (.leaf
  12884901924) (.leaf 18446744069414584362)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 4294967295) (.leaf 4294967314) (.leaf 17179869226) (.leaf
  18446744069414584332) (.leaf 12884901887) (.leaf 12884901894)) (.node (.leaf 18) (.leaf
  17179869186) (.leaf 21474836480) (.leaf 25769803778) (.leaf 17179869187) (.leaf 21474836492)
  (.leaf 77309411331) .zero) .zero .zero) .zero .zero .zero .zero) .zero .zero .zero .zero .zero
  .zero) } : WSlab)

@[expose] noncomputable def shard9Out : WSlab :=
  (shard9In.patchWords [(40, 132), (306, 57), (320, 988), (321, 24), (357, 24), (457, 12884901888),
  (479, 4294967295), (480, 18446744069414584323), (481, 17179869237), (482, 0), (483, 25769803777),
  (484, 25769803805), (485, 34359738377), (486, 34359738409), (491, 21474836483), (559,
  8589934592), (565, 12884901888), (570, 17179869187), (571, 4294967298), (574, 4294967301), (576,
  17179869187), (577, 4294967299), (580, 4294967301), (682, 0), (683, 4294967302), (684,
  17179869214), (685, 18446744069414584344), (686, 4294967295), (687, 0), (688, 4294967308), (689,
  4294967320), (690, 18446744069414584356), (696, 4294967295), (697, 4294967314), (698,
  17179869226), (699, 18446744069414584356), (702, 12884901887), (703, 12884901894), (704,
  8589934610), (705, 12884901918), (706, 18446744069414584362), (708, 21474836479), (709,
  17179869196), (710, 17179869184), (711, 17179869184), (712, 18446744069414584344), (731,
  18446744073709551615), (732, 18446744073709551615), (733, 18446744073709551615), (734,
  18446744073709551615), (735, 18446744073709551615), (745, 17179869184), (747, 128849018882),
  (749, 21474836516), (750, 180388626435)])

@[expose] noncomputable def shard9Memo : UCallMemo :=
  { fnId := 204, args := shard9Args, memIn := shard9In,
    rets := shard9Rets, memOut := shard9Out }

private theorem shard9_eval :
    interpUMemo 3 cdclUTbl [] 142 []
      (pushListRev shard9Args []) uf_204 shard9In =
      some (shard9Rets, shard9Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky_scan` (shard 9, `5312` IR steps). -/
theorem shard9_run :
    USlabRun kissatModule "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard9Args shard9In shard9Rets shard9Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 204)
    (fun _ h => by cases h) rfl rfl shard9_eval

/-! ## Shard 10 -/

@[expose] noncomputable def shard10Args : List Nat :=
  [6488]

@[expose] noncomputable def shard10Rets : List Nat := [0]

@[expose] noncomputable def shard10In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf
  1125899906842625) .zero .zero .zero) (.node (.leaf 88) .zero .zero .zero .zero .zero .zero .zero)
  .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero (.node .zero .zero .zero
  (.leaf 3) (.leaf 8) (.leaf 4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 111)
  (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf
  8552) (.leaf 9552) (.leaf 10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000)
  (.leaf 4294967295) .zero .zero (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf
  8184) (.leaf 7832) .zero (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node
  (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768)
  (.leaf 7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848))
  (.node (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero (.leaf 78) .zero (.leaf 4294967295))
  (.node (.leaf 8) .zero .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf 1000)
  .zero .zero .zero .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf 1000)
  .zero)) (.node (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero
  (.leaf 3) (.leaf 7704)) (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928)
  (.leaf 8040) (.leaf 8064) (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf
  10320) .zero .zero (.leaf 10320) .zero) (.node (.leaf 8472) .zero (.leaf 100) .zero .zero (.leaf
  8810) (.leaf 1) (.leaf 44051)) .zero .zero (.node .zero (.leaf 22) .zero .zero .zero .zero .zero
  .zero)) (.node (.node .zero .zero (.leaf 65793) (.leaf 4917737555065) (.leaf 1145) .zero .zero
  (.leaf 18446744073709551615)) (.node (.leaf 4294967295) (.leaf 12884901892) .zero (.leaf
  4294967298) .zero (.leaf 12884901889) (.leaf 5) .zero) (.node .zero (.leaf 18446744073709551615)
  (.leaf 4294967295) .zero .zero .zero .zero (.leaf 4294967295)) (.node (.leaf 1) (.leaf
  8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3) .zero (.leaf 1) (.leaf 21474836479))
  (.node (.leaf 18446744069414584323) (.leaf 34359738435) (.leaf 34359738467) (.leaf 17179869237)
  (.leaf 17179869279) (.leaf 34359738449) .zero (.leaf 4294967296)) (.node (.leaf 12884901890)
  (.leaf 21474836484) (.leaf 17179869186) (.leaf 3) (.leaf 12884901889) (.leaf 5) .zero .zero)
  (.node (.leaf 5) .zero .zero .zero .zero .zero .zero .zero) (.node .zero .zero (.leaf
  4602678819172646912) (.leaf 4604180019048437078) .zero .zero .zero .zero))) (.node (.node .zero
  (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 6)) (.node .zero .zero (.leaf
  12884901888) .zero .zero .zero .zero .zero) .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero (.leaf 8589934592) (.leaf 3)
  (.leaf 8589934596)) (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 21474836480) (.leaf
  8589934592) (.leaf 3) (.leaf 12884901892) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf
  21474836480) (.leaf 8589934592) (.leaf 4294967299) (.leaf 8589934596) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 21474836481) (.leaf 8589934592))) (.node (.node (.leaf 4294967299) (.leaf
  12884901892) (.leaf 8589934592) (.leaf 12884901891) (.leaf 21474836481) .zero .zero .zero) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.node .zero .zero
  (.leaf 18446744069414584320) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967302)
  (.leaf 18446744069414584350) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836479) (.leaf 8589934592)
  (.leaf 17179869190) (.leaf 12884901900) (.leaf 18446744069414584338)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero (.leaf 4294967308)
  (.leaf 4294967320) (.leaf 18446744069414584356) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 4294967295) (.leaf 4294967314) (.leaf 17179869226) (.leaf
  8589934616) (.leaf 17179869214) (.leaf 12884901924) (.leaf 18446744069414584362)) (.node (.leaf
  18446744073709551615) (.leaf 17179869183) (.leaf 12884901924) (.leaf 12884901900) (.leaf
  12884901906) (.leaf 12884901924) (.leaf 42) .zero) (.node .zero (.leaf 4) (.leaf 17179869184)
  (.leaf 103079215105) (.leaf 8589934593) (.leaf 4294967326) (.leaf 180388626435) .zero) .zero
  .zero) .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero) } : WSlab)

@[expose] noncomputable def shard10Out : WSlab :=
  (shard10In.patchWords [(40, 176), (306, 77), (320, 976), (321, 30), (357, 44), (365, 2), (481,
  34359738429), (482, 34359738437), (483, 34359738369), (484, 34359738397), (485, 9), (486, 41),
  (491, 21474836483), (502, 4294967296), (503, 2), (559, 17179869186), (565, 17179869187), (570,
  8589934595), (571, 17179869185), (576, 12884901891), (577, 17179869185), (682, 21474836480),
  (683, 21474836486), (684, 17179869214), (685, 24), (686, 18446744069414584320), (696,
  25769803775), (697, 21474836498), (698, 17179869226), (699, 36), (700, 18446744069414584332),
  (708, 18446744073709551615), (709, 18446744073709551615), (710, 18446744073709551615), (712,
  21474836479), (713, 17179869196), (714, 8589934592), (715, 12884901894), (716, 8589934610), (717,
  12884901912), (718, 8589934628), (719, 12884901918), (720, 18446744069414584362), (729,
  18446744073709551615), (730, 18446744073709551615), (731, 18446744073709551615), (732,
  18446744073709551615), (733, 18446744073709551615), (734, 18446744073709551615), (735,
  18446744073709551615), (737, 18446744073709551615), (738, 4294967295), (739, 4294967314), (740,
  17179869226), (741, 18446744069414584332), (742, 12884901887), (743, 12884901894), (744, 18),
  (745, 8589934592), (746, 6), (747, 77309411331)])

@[expose] noncomputable def shard10Memo : UCallMemo :=
  { fnId := 206, args := shard10Args, memIn := shard10In,
    rets := shard10Rets, memOut := shard10Out }

private theorem shard10_eval :
    interpUMemo 3 cdclUTbl [shard9Memo] 177 []
      (pushListRev shard10Args []) uf_206 shard10In =
      some (shard10Rets, shard10Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 10, `12101` IR steps). -/
theorem shard10_run :
    USlabRun kissatModule "kissat_lucky" [i64] [i64]
      shard10Args shard10In shard10Rets shard10Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard9Memo]) (fnId := 206)
    ?_ rfl rfl shard10_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  · cases hsig; exact shard9_run

/-! ## Shard 11 -/

@[expose] noncomputable def shard11Args : List Nat :=
  [6488]

@[expose] noncomputable def shard11Rets : List Nat := [20]

@[expose] noncomputable def shard11In : WSlab :=
shard10In

@[expose] noncomputable def shard11Out : WSlab :=
  (shard11In.patchWords [(12, 9223372036854775811), (13, 3), (15, 4539475544231527786), (17,
  4607182148586741918), (23, 5), (24, 4), (40, 176), (306, 77), (317, 2), (318, 1), (320, 970),
  (321, 12), (322, 1), (323, 1), (341, 5), (342, 2), (357, 46), (358, 12), (360, 6), (362, 1),
  (363, 2), (365, 2), (366, 3), (367, 5), (374, 22), (375, 4294967295), (376, 4294967295), (377,
  4294967295), (378, 0), (379, 8), (391, 4606644799009789526), (393, 4607182238656933034), (398,
  0), (419, 1), (427, 1), (428, 1), (441, 3), (442, 3), (443, 2199006544383), (447, 16712191),
  (451, 4913442587768), (452, 1144), (457, 4294967298), (459, 1), (461, 21474836482), (471,
  18446744073709551615), (472, 4294967295), (473, 18446744073709551615), (475, 34359738375), (476,
  6), (479, 17179869183), (480, 18446744069414584322), (481, 25769803837), (482, 34359738437),
  (483, 34359738369), (484, 30064771101), (485, 9), (486, 4294967337), (487, 17179869184), (488,
  21474836481), (489, 12884901890), (491, 21474836483), (493, 4294967296), (494, 2), (502,
  4294967296), (503, 2), (533, 5564007421553296200), (534, 1), (536, 4607182418800017408), (538,
  4607182418800017408), (540, 4607182418800017408), (542, 4607182418800017408), (544, 500), (559,
  17179869186), (565, 17179869187), (566, 8590458880), (570, 8589934595), (571, 17179869185), (576,
  12884901891), (577, 17179869185), (578, 8590458880), (682, 21474836480), (683, 21474836486),
  (684, 17179869214), (685, 24), (686, 18446744069414584320), (696, 25769803775), (697,
  17179869226), (698, 36), (699, 9223372058329612300), (702, 9223372054034644991), (708,
  18446744073709551615), (709, 18446744073709551615), (710, 18446744073709551615), (712,
  21474836479), (713, 17179869196), (714, 8589934592), (715, 18446744069414584326), (716,
  12884901887), (717, 12884901912), (718, 8589934628), (719, 12884901918), (720,
  18446744069414584362), (729, 18446744073709551615), (730, 18446744073709551615), (731,
  18446744073709551615), (732, 18446744073709551615), (733, 18446744073709551615), (734,
  18446744073709551615), (735, 18446744073709551615), (737, 18446744073709551615), (738,
  4294967295), (739, 4294967314), (740, 17179869226), (741, 18446744069414584332), (742,
  12884901887), (743, 12884901894), (744, 18), (745, 8589934592), (746, 6), (747, 77309411331)])

@[expose] noncomputable def shard11Memo : UCallMemo :=
  { fnId := 415, args := shard11Args, memIn := shard11In,
    rets := shard11Rets, memOut := shard11Out }

private theorem shard11_eval :
    interpUMemo 3 cdclUTbl [shard10Memo] 306 []
      (pushListRev shard11Args []) uf_415 shard11In =
      some (shard11Rets, shard11Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_search` (shard 11, `13629` IR steps). -/
theorem shard11_run :
    USlabRun kissatModule "kissat_search" [i64] [i64]
      shard11Args shard11In shard11Rets shard11Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard10Memo]) (fnId := 415)
    ?_ rfl rfl shard11_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  · cases hsig; exact shard10_run

/-! ## Shard 12 -/

@[expose] noncomputable def shard12Args : List Nat :=
  [4096, 86, 4182, 6144, 1024, 0]

@[expose] noncomputable def shard12Rets : List Nat := [20]

@[expose] noncomputable def shard12In : WSlab :=
cdclInitSlab

@[expose] noncomputable def shard12Out : WSlab :=
shard11Out

@[expose] noncomputable def shard12Memo : UCallMemo :=
  { fnId := 416, args := shard12Args, memIn := shard12In,
    rets := shard12Rets, memOut := shard12Out }

private theorem shard12_eval :
    interpUMemo 3 cdclUTbl [shard1Memo, shard8Memo, shard11Memo] 307 []
      (pushListRev shard12Args []) uf_416 shard12In =
      some (shard12Rets, shard12Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes_seeded` (shard 12, `4029` IR steps). -/
theorem shard12_run :
    USlabRun kissatModule "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard12Args shard12In shard12Rets shard12Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard1Memo, shard8Memo, shard11Memo]) (fnId := 416)
    ?_ rfl rfl shard12_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard1_run
  · cases hsig; exact shard8_run
  · cases hsig; exact shard11_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
