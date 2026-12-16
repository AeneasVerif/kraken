/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shards 1..6
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-! ## Shard 1 -/

@[expose] noncomputable def shard1Args : List Nat :=
  [6488, 4182]

@[expose] noncomputable def shard1Rets : List Nat := [1]

@[expose] noncomputable def shard1In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero .zero .zero .zero .zero) .zero .zero .zero .zero) .zero .zero .zero (.node .zero .zero
  .zero .zero .zero (.node .zero .zero .zero (.leaf 3) (.leaf 8) (.leaf 4105) (.leaf 8) (.leaf
  250)) (.node (.leaf 126) .zero (.leaf 1) (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736)
  (.leaf 7752)) (.node (.leaf 7944) (.leaf 8552) (.leaf 9552) (.leaf 10056) (.leaf 7784) .zero
  .zero .zero)) (.node (.node (.leaf 1024) (.leaf 4294967295) .zero .zero (.leaf 7800) (.leaf 7816)
  (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184) (.leaf 7832) .zero (.leaf 4607182418800017408)
  (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero
  .zero .zero .zero) (.node (.leaf 7768) (.leaf 7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf
  7688) (.leaf 8016) (.leaf 7848)) (.node (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero
  .zero .zero (.leaf 4294967295)) .zero (.node .zero .zero .zero (.leaf 1000) .zero .zero .zero
  (.leaf 4294967295)) (.node (.leaf 4294967295) (.leaf 4294967295) .zero .zero .zero .zero (.leaf
  1000) .zero)) (.node (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero
  .zero (.leaf 7704)) (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928)
  (.leaf 8040) (.leaf 8064) (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf
  10320) .zero .zero (.leaf 10320) .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf
  100) .zero .zero (.leaf 2000) .zero (.leaf 5000)) .zero .zero .zero) (.node (.node .zero .zero
  (.leaf 65793) .zero .zero .zero .zero (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  .zero .zero .zero .zero .zero .zero .zero) (.node .zero (.leaf 18446744073709551615) (.leaf
  4294967295) .zero .zero .zero .zero (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) .zero .zero .zero .zero .zero .zero
  (.leaf 4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) .zero .zero .zero .zero .zero
  .zero) .zero .zero)) (.node (.node .zero .zero .zero .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero .zero .zero .zero) .zero .zero)
  .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero) } : WSlab)

@[expose] noncomputable def shard1Out : WSlab :=
  (shard1In.patchWords [(301, 4182), (302, 0), (305, 48), (306, 33), (360, 8), (375, 0), (376, 2),
  (377, 2), (378, 3), (379, 3), (398, 3), (451, 4917737555065), (452, 1145), (461, 12884901889),
  (462, 5), (471, 4294967295), (472, 1), (473, 8589934593), (475, 8589934593), (476, 3), (481,
  34359738369), (482, 34359738385), (483, 34359738377), (484, 34359738393), (490, 8589934592),
  (491, 12884901889), (506, 4602678819172646912), (507, 4604180019048437078), (527, 6), (530,
  12884901888), (557, 8589934592), (558, 3), (559, 17179869186), (560, 8589934592), (561, 3), (562,
  21474836482), (563, 8589934592), (564, 3), (565, 17179869187), (566, 8589934592), (567, 3), (568,
  21474836483), (569, 8589934592), (570, 4294967299), (571, 17179869186), (572, 8589934592), (573,
  4294967299), (574, 21474836482), (575, 8589934592), (576, 4294967299), (577, 17179869187), (578,
  8589934592), (579, 4294967299), (580, 21474836483), (682, 8589934592), (683, 8589934592), (684,
  12884901894), (685, 12884901900), (686, 18), (688, 4294967302), (689, 4294967320), (690,
  8589934622), (691, 8589934616), (692, 12884901918), (693, 12884901924), (694, 42), (695, 12),
  (696, 4294967314), (697, 4294967332), (698, 4294967338), (699, 8589934622), (700, 8589934616),
  (701, 12884901918), (702, 12884901924), (703, 42), (704, 12), (705, 4294967314), (706,
  4294967332), (707, 18446744069414584362), (708, 18446744073709551615), (709, 4294967295)])

@[expose] noncomputable def shard1Memo : UCallMemo :=
  { fnId := 130, args := shard1Args, memIn := shard1In,
    rets := shard1Rets, memOut := shard1Out }

private theorem shard1_eval :
    interpUMemo 3 cdclUTbl [] 131 []
      (pushListRev shard1Args []) uf_130 shard1In =
      some (shard1Rets, shard1Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_parse_dimacs_body` (shard 1, `12736` IR steps). -/
theorem shard1_run :
    USlabRun kissatModule "kissat_parse_dimacs_body" [i64, i64] [i64]
      shard1Args shard1In shard1Rets shard1Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 130)
    (fun _ h => by cases h) rfl rfl shard1_eval

/-! ## Shard 2 -/

@[expose] noncomputable def shard2Args : List Nat :=
  [6488, 1, 0]

@[expose] noncomputable def shard2Rets : List Nat := [0]

@[expose] noncomputable def shard2In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero .zero .zero .zero .zero) .zero (.node (.leaf 60) .zero .zero .zero .zero .zero .zero .zero)
  .zero .zero) .zero .zero .zero (.node .zero .zero .zero .zero .zero (.node .zero .zero .zero
  (.leaf 3) (.leaf 8) (.leaf 4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 69)
  (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf
  8552) (.leaf 9552) (.leaf 10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1006)
  (.leaf 36) .zero .zero (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184)
  (.leaf 7832) .zero (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf
  7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node
  (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero (.leaf 36) .zero (.leaf 4294967295)) (.node
  (.leaf 8) .zero .zero .zero (.leaf 1) (.leaf 2) .zero .zero) (.node .zero .zero .zero (.leaf
  1000) .zero .zero .zero .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf
  1000) .zero)) (.node (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero
  (.leaf 3) (.leaf 7704)) (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928)
  (.leaf 8040) (.leaf 8064) (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf
  10320) .zero .zero (.leaf 10320) .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf
  100) .zero .zero (.leaf 2000) .zero (.leaf 5000)) .zero .zero .zero) (.node (.node .zero .zero
  (.leaf 65793) (.leaf 4917737555065) (.leaf 1145) .zero .zero (.leaf 18446744073709551615)) (.node
  (.leaf 4294967295) (.leaf 8589934597) .zero (.leaf 4294967298) .zero (.leaf 12884901889) (.leaf
  5) .zero) (.node .zero (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero
  (.leaf 4294967295)) (.node (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593)
  (.leaf 3) .zero (.leaf 1) (.leaf 25769803775)) (.node (.leaf 18446744069414584322) (.leaf
  17179869245) (.leaf 17179869249) (.leaf 34359738377) (.leaf 34359738393) (.leaf 45) (.leaf
  34359738421) (.leaf 4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf
  8589934592) (.leaf 12884901889) .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero
  .zero (.leaf 4294967296) (.leaf 2)) (.node .zero .zero (.leaf 4602678819172646912) (.leaf
  4604180019048437078) .zero .zero .zero .zero))) (.node (.node .zero (.node .zero .zero .zero
  .zero .zero .zero .zero (.leaf 6)) (.node .zero .zero (.leaf 12884901888) .zero .zero .zero .zero
  .zero) .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero
  .zero (.leaf 8589934592) (.leaf 8589934595) (.leaf 17179869184)) (.node (.leaf 8589934592) (.leaf
  8589934595) (.leaf 5) (.leaf 8589934592) (.leaf 12884901891) (.leaf 17179869184) (.leaf
  8589934592) (.leaf 12884901891)) (.node (.leaf 5) (.leaf 8589934592) (.leaf 8589934595) (.leaf
  17179869185) (.leaf 8589934592) (.leaf 8589934595) (.leaf 4294967301) (.leaf 8589934592))) (.node
  (.node (.leaf 12884901891) (.leaf 17179869185) (.leaf 8589934592) (.leaf 12884901891) (.leaf
  4294967301) .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) (.node .zero .zero
  .zero .zero .zero (.node .zero .zero (.leaf 18446744069414584320) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero) (.node (.leaf
  4294967302) (.leaf 4294967320) (.leaf 18446744069414584350) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 12)) (.node (.leaf
  4294967314) (.leaf 4294967332) (.leaf 18446744069414584362) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615))) (.node (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 12884901887) (.leaf 12884901894)
  (.leaf 8589934610) (.leaf 12884901918)) (.node (.leaf 8589934634) (.leaf 12884901888) (.leaf
  8589934604) (.leaf 12884901912) (.leaf 36) .zero .zero .zero) .zero .zero .zero (.node .zero
  (.leaf 8589934592) .zero (.leaf 51539607555) (.leaf 8589934593) (.leaf 4294967320) (.leaf
  154618822659) .zero) .zero .zero) .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero) }
  : WSlab)

@[expose] noncomputable def shard2Out : WSlab :=
  (shard2In.patchWords [(40, 88), (306, 93), (320, 1000), (321, 30), (357, 60), (457, 12884901892),
  (479, 21474836479), (480, 18446744069414584323), (481, 34359738437), (482, 34359738445), (483,
  17179869193), (484, 17179869209), (485, 34359738453), (486, 53), (558, 3), (559, 8589934596),
  (562, 21474836480), (564, 3), (565, 12884901892), (568, 21474836480), (570, 4294967299), (571,
  8589934596), (574, 21474836481), (576, 4294967299), (577, 12884901892), (580, 21474836481), (687,
  4294967302), (688, 18446744069414584350), (689, 18446744073709551615), (690,
  18446744073709551615), (695, 4294967314), (696, 18446744069414584362), (697,
  18446744073709551615), (698, 18446744073709551615), (708, 18446744073709551615), (709,
  18446744073709551615), (710, 18446744073709551615), (711, 18446744073709551615), (712,
  18446744073709551615), (713, 18446744073709551615), (714, 18446744073709551615), (715,
  18446744073709551615), (716, 12884901887), (717, 12884901888), (718, 8589934604), (719,
  12884901894), (720, 8589934610), (721, 12884901912), (722, 8589934628), (723, 12884901918), (724,
  42), (725, 4294967308), (726, 36), (727, 4294967296), (728, 24), (745, 4), (746, 17179869184),
  (747, 103079215105), (749, 4294967326), (750, 180388626435)])

@[expose] noncomputable def shard2Memo : UCallMemo :=
  { fnId := 204, args := shard2Args, memIn := shard2In,
    rets := shard2Rets, memOut := shard2Out }

private theorem shard2_eval :
    interpUMemo 3 cdclUTbl [] 90 []
      (pushListRev shard2Args []) uf_204 shard2In =
      some (shard2Rets, shard2Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky_scan` (shard 2, `4468` IR steps). -/
theorem shard2_run :
    USlabRun kissatModule "kissat_lucky_scan" [i64, .bool, .bool] [i64]
      shard2Args shard2In shard2Rets shard2Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 204)
    (fun _ h => by cases h) rfl rfl shard2_eval

/-! ## Shard 3 -/

@[expose] noncomputable def shard3Args : List Nat :=
  [6488]

@[expose] noncomputable def shard3Rets : List Nat := [0]

@[expose] noncomputable def shard3In : WSlab :=
shard1Out

@[expose] noncomputable def shard3Out : WSlab :=
  (shard3In.patchWords [(40, 88), (306, 93), (320, 1000), (321, 30), (357, 60), (365, 2), (457,
  12884901892), (459, 4294967298), (478, 1), (479, 21474836479), (480, 18446744069414584323), (481,
  34359738437), (482, 34359738445), (483, 17179869193), (484, 17179869209), (485, 34359738453),
  (486, 53), (502, 4294967296), (503, 2), (559, 8589934596), (561, 8589934595), (562, 21474836480),
  (565, 12884901892), (567, 12884901891), (568, 21474836480), (571, 8589934596), (573, 8589934595),
  (574, 21474836481), (577, 12884901892), (579, 12884901891), (580, 21474836481), (682,
  18446744069414584320), (683, 18446744073709551615), (684, 18446744073709551615), (685,
  18446744073709551615), (686, 4294967295), (687, 4294967302), (688, 18446744069414584350), (689,
  18446744073709551615), (690, 18446744073709551615), (691, 18446744073709551615), (692,
  18446744073709551615), (693, 18446744073709551615), (694, 4294967295), (695, 4294967314), (696,
  18446744069414584362), (697, 18446744073709551615), (698, 18446744073709551615), (699,
  18446744073709551615), (700, 18446744073709551615), (701, 18446744073709551615), (702,
  18446744073709551615), (703, 18446744073709551615), (704, 18446744073709551615), (705,
  18446744073709551615), (706, 18446744073709551615), (707, 18446744073709551615), (709,
  18446744073709551615), (710, 18446744073709551615), (711, 18446744073709551615), (712,
  18446744073709551615), (713, 18446744073709551615), (714, 18446744073709551615), (715,
  18446744073709551615), (716, 12884901887), (717, 12884901888), (718, 8589934604), (719,
  12884901894), (720, 8589934610), (721, 12884901912), (722, 8589934628), (723, 12884901918), (724,
  42), (725, 4294967308), (726, 36), (727, 4294967296), (728, 24), (745, 4), (746, 17179869184),
  (747, 103079215105), (748, 8589934593), (749, 4294967326), (750, 180388626435)])

@[expose] noncomputable def shard3Memo : UCallMemo :=
  { fnId := 206, args := shard3Args, memIn := shard3In,
    rets := shard3Rets, memOut := shard3Out }

private theorem shard3_eval :
    interpUMemo 3 cdclUTbl [shard2Memo] 177 []
      (pushListRev shard3Args []) uf_206 shard3In =
      some (shard3Rets, shard3Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 3, `11881` IR steps). -/
theorem shard3_run :
    USlabRun kissatModule "kissat_lucky" [i64] [i64]
      shard3Args shard3In shard3Rets shard3Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard2Memo]) (fnId := 206)
    ?_ rfl rfl shard3_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  · cases hsig; exact shard2_run

/-! ## Shard 4 -/

@[expose] noncomputable def shard4Args : List Nat :=
  [6488, 100]

@[expose] noncomputable def shard4Rets : List Nat := [8810]

@[expose] noncomputable def shard4In : WSlab :=
shard3Out

@[expose] noncomputable def shard4Out : WSlab :=
shard4In

@[expose] noncomputable def shard4Memo : UCallMemo :=
  { fnId := 28, args := shard4Args, memIn := shard4In,
    rets := shard4Rets, memOut := shard4Out }

private theorem shard4_eval :
    interpUMemo 3 cdclUTbl [] 144 []
      (pushListRev shard4Args []) uf_28 shard4In =
      some (shard4Rets, shard4Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_scale_delta_probe` (shard 4, `3982` IR steps). -/
theorem shard4_run :
    USlabRun kissatModule "kissat_scale_delta_probe" [i64, i64] [i64]
      shard4Args shard4In shard4Rets shard4Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 28)
    (fun _ h => by cases h) rfl rfl shard4_eval

/-! ## Shard 5 -/

@[expose] noncomputable def shard5Args : List Nat :=
  [6488]

@[expose] noncomputable def shard5Rets : List Nat := [1]

@[expose] noncomputable def shard5In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero (.leaf 1) .zero .zero .zero) (.node (.leaf 1) .zero .zero .zero .zero .zero .zero .zero)
  (.node (.leaf 88) .zero .zero .zero .zero .zero .zero .zero) .zero .zero) .zero .zero .zero
  (.node .zero .zero .zero .zero .zero (.node .zero .zero .zero (.leaf 3) (.leaf 8) (.leaf 4182)
  .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 63) (.leaf 7640) (.leaf 7664) (.leaf
  7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf 8552) (.leaf 9552) (.leaf 10056)
  (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000) (.leaf 4294967295) .zero .zero (.leaf
  7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184) (.leaf 7832) .zero (.leaf
  4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf 1048576) (.leaf 1024)
  (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf 7864) (.leaf 7880) (.leaf
  7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node (.leaf 10152) (.leaf 8216)
  (.leaf 42) (.leaf 8) .zero (.leaf 30) .zero (.leaf 4294967295)) (.node (.leaf 8) .zero .zero
  .zero (.leaf 1) .zero .zero .zero) (.node .zero .zero .zero (.leaf 1000) .zero .zero .zero .zero)
  (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf 1000) .zero)) (.node (.node
  (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf 4607182418800017408)) (.node
  .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero (.leaf 3) (.leaf 7704)) (.node
  (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928) (.leaf 8040) (.leaf 8064) (.leaf
  8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf 10320) .zero .zero (.leaf 10320)
  .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf 100) .zero .zero (.leaf 8810)
  (.leaf 1) (.leaf 44051)) .zero .zero .zero) (.node (.node .zero .zero (.leaf 65793) (.leaf
  4917737555065) (.leaf 1145) .zero .zero (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  (.leaf 12884901892) .zero (.leaf 4294967298) .zero (.leaf 12884901889) (.leaf 5) .zero) (.node
  .zero (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero (.leaf 4294967295))
  (.node (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3) .zero (.leaf
  1) (.leaf 21474836479)) (.node (.leaf 18446744069414584323) (.leaf 34359738387) (.leaf
  34359738419) (.leaf 17179869189) (.leaf 17179869231) (.leaf 34359738401) .zero (.leaf
  4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero .zero) (.node .zero .zero .zero
  .zero .zero .zero (.leaf 4294967296) (.leaf 2)) (.node .zero .zero (.leaf 4602678819172646912)
  (.leaf 4604180019048437078) .zero .zero .zero .zero))) (.node (.node .zero (.node .zero .zero
  .zero .zero .zero .zero .zero (.leaf 6)) (.node .zero .zero (.leaf 12884901888) .zero .zero .zero
  .zero .zero) .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) .zero .zero (.leaf 8589934592) (.leaf 3) (.leaf 8589934596)) (.node (.leaf
  8589934592) (.leaf 8589934595) (.leaf 21474836480) (.leaf 8589934592) (.leaf 3) (.leaf
  12884901892) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf 21474836480) (.leaf
  8589934592) (.leaf 4294967299) (.leaf 8589934596) (.leaf 8589934592) (.leaf 8589934595) (.leaf
  21474836481) (.leaf 8589934592))) (.node (.node (.leaf 4294967299) (.leaf 12884901892) (.leaf
  8589934592) (.leaf 12884901891) (.leaf 21474836481) .zero .zero .zero) .zero .zero .zero .zero
  .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.node .zero .zero (.leaf
  18446744069414584320) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967302) (.leaf
  18446744069414584350) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836479) (.leaf 8589934592) (.leaf
  17179869190) (.leaf 12884901900) (.leaf 18446744069414584338)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero (.leaf 4294967308)
  (.leaf 4294967320) (.leaf 18446744069414584356) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967314) (.leaf 17179869226) (.leaf
  8589934616) (.leaf 17179869214) (.leaf 12884901924) (.leaf 18446744069414584362)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 4294967295) .zero .zero .zero .zero .zero .zero .zero) .zero
  (.node .zero (.leaf 4) (.leaf 17179869184) (.leaf 103079215105) (.leaf 8589934593) (.leaf
  4294967326) (.leaf 180388626435) .zero) .zero .zero) .zero .zero .zero .zero) .zero .zero .zero
  .zero .zero .zero) } : WSlab)

@[expose] noncomputable def shard5Out : WSlab :=
  (shard5In.patchWords [(306, 69), (357, 20), (426, 1), (481, 34359738377), (482, 34359738413),
  (483, 34359738369), (484, 34359738405), (485, 34359738391), (486, 34359738425), (490, 2), (491,
  17179869189), (492, 12884901889), (682, 12884901888), (683, 12884901888), (684, 12884901894),
  (685, 12884901912), (686, 12884901918), (687, 12884901888), (688, 12884901894), (689,
  12884901900), (690, 18446744069414584338), (691, 18446744073709551615), (692,
  18446744073709551615), (693, 17179869183), (694, 12884901888), (695, 12884901900), (696,
  12884901912), (697, 18446744069414584356), (698, 18446744073709551615), (699,
  18446744073709551615), (700, 17179869183), (701, 12884901900), (702, 12884901906), (703,
  12884901924), (704, 12884901930), (705, 12884901912), (706, 12884901918), (707, 12884901924),
  (708, 18446744069414584362), (709, 18446744073709551615), (710, 17179869183), (711, 12884901894),
  (712, 12884901906), (713, 12884901918), (714, 18446744069414584362), (716, 17179869183), (717,
  12884901894), (718, 12884901912), (719, 18446744069414584350), (720, 17179869183), (721,
  12884901888), (722, 12884901894), (723, 12884901900), (724, 18446744069414584338), (728,
  17179869183), (729, 12884901894), (730, 12884901906), (731, 12884901918), (732, 12884901888),
  (733, 12884901900), (734, 12884901912), (735, 12884901924), (736, 12884901912), (737,
  12884901918), (738, 12884901924), (739, 12884901900), (740, 12884901906), (741, 12884901924),
  (742, 42)])

@[expose] noncomputable def shard5Memo : UCallMemo :=
  { fnId := 251, args := shard5Args, memIn := shard5In,
    rets := shard5Rets, memOut := shard5Out }

private theorem shard5_eval :
    interpUMemo 3 cdclUTbl [] 240 []
      (pushListRev shard5Args []) uf_251 shard5In =
      some (shard5Rets, shard5Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_enter_dense_mode` (shard 5, `7461` IR steps). -/
theorem shard5_run :
    USlabRun kissatModule "kissat_enter_dense_mode" [i64] [.bool]
      shard5Args shard5In shard5Rets shard5Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 251)
    (fun _ h => by cases h) rfl rfl shard5_eval

/-! ## Shard 6 -/

@[expose] noncomputable def shard6Args : List Nat :=
  [6488]

@[expose] noncomputable def shard6Rets : List Nat := [1]

@[expose] noncomputable def shard6In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1) (.leaf 1) .zero .zero .zero .zero .zero
  .zero) (.node (.leaf 88) .zero .zero .zero .zero .zero .zero .zero) .zero .zero) .zero .zero
  .zero (.node .zero .zero .zero .zero .zero (.node .zero .zero .zero (.leaf 3) (.leaf 8) (.leaf
  4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 63) (.leaf 7640) (.leaf 7664)
  (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf 8552) (.leaf 9552) (.leaf
  10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000) (.leaf 4294967295) .zero .zero
  (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184) (.leaf 7832) .zero
  (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf 1048576) (.leaf
  1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf 7864) (.leaf 7880)
  (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node (.leaf 10152) (.leaf
  8216) (.leaf 42) (.leaf 8) .zero (.leaf 30) .zero (.leaf 4294967295)) (.node (.leaf 8) .zero
  .zero .zero (.leaf 1) .zero .zero .zero) (.node .zero .zero .zero (.leaf 1000) .zero .zero .zero
  .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf 1000) .zero)) (.node
  (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf 4607182418800017408))
  (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero (.leaf 3) (.leaf 7704))
  (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928) (.leaf 8040) (.leaf 8064)
  (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf 10320) .zero .zero (.leaf
  10320) .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf 100) .zero .zero (.leaf
  8810) (.leaf 1) (.leaf 44051)) .zero .zero .zero) (.node (.node .zero .zero (.leaf 65793) (.leaf
  4917737555065) (.leaf 1145) .zero .zero (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  (.leaf 12884901892) .zero (.leaf 4294967298) .zero (.leaf 12884901889) (.leaf 5) .zero) (.node
  .zero (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero (.leaf 4294967295))
  (.node (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3) .zero (.leaf
  1) (.leaf 21474836479)) (.node (.leaf 18446744069414584323) (.leaf 34359738387) (.leaf
  34359738419) (.leaf 17179869189) (.leaf 17179869231) (.leaf 34359738401) .zero (.leaf
  4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 2) (.leaf 17179869189) (.leaf
  12884901889) .zero .zero .zero) (.node .zero .zero .zero .zero .zero .zero (.leaf 4294967296)
  (.leaf 2)) (.node .zero .zero (.leaf 4602678819172646912) (.leaf 4604180019048437078) .zero .zero
  .zero .zero))) (.node (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 6))
  (.node .zero .zero (.leaf 12884901888) .zero .zero .zero .zero .zero) .zero (.node .zero .zero
  .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero .zero (.leaf 8589934592) (.leaf
  3) (.leaf 8589934596)) (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 21474836480) (.leaf
  8589934592) (.leaf 3) (.leaf 12884901892) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf
  21474836480) (.leaf 8589934592) (.leaf 4294967299) (.leaf 8589934596) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 21474836481) (.leaf 8589934592))) (.node (.node (.leaf 4294967299) (.leaf
  12884901892) (.leaf 8589934592) (.leaf 12884901891) (.leaf 21474836481) .zero .zero .zero) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.node .zero .zero
  (.leaf 18446744069414584320) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967302)
  (.leaf 18446744069414584350) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836479) (.leaf 8589934592)
  (.leaf 17179869190) (.leaf 12884901900) (.leaf 18446744069414584338)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero (.leaf 4294967308)
  (.leaf 4294967320) (.leaf 18446744069414584356) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967314) (.leaf 17179869226) (.leaf
  8589934616) (.leaf 17179869214) (.leaf 12884901924) (.leaf 18446744069414584362)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 17179869183) (.leaf 12884901894) (.leaf 12884901912) (.leaf
  18446744069414584350)) (.node (.leaf 17179869183) (.leaf 12884901888) (.leaf 12884901894) (.leaf
  12884901900) (.leaf 18446744069414584338) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 17179869183) (.leaf
  12884901894) (.leaf 12884901906) (.leaf 12884901918) (.leaf 12884901888) (.leaf 12884901900)
  (.leaf 12884901912) (.leaf 12884901924)) (.node (.leaf 12884901912) (.leaf 12884901918) (.leaf
  12884901924) (.leaf 12884901900) (.leaf 12884901906) (.leaf 12884901924) (.leaf 42) .zero) (.node
  .zero (.leaf 4) (.leaf 17179869184) (.leaf 103079215105) (.leaf 8589934593) (.leaf 4294967326)
  (.leaf 180388626435) .zero) .zero .zero) .zero .zero .zero .zero) .zero .zero .zero .zero .zero
  .zero) } : WSlab)

@[expose] noncomputable def shard6Out : WSlab :=
  (shard6In.patchWords [(36, 1125899906842624), (306, 49), (357, 16), (441, 22), (481,
  34359738377), (482, 34359738405), (483, 17179869185), (484, 17179869217), (485, 34359738387),
  (490, 17179869186), (491, 3), (493, 5), (496, 5), (502, 0), (503, 0), (682, 0), (683,
  4294967302), (684, 18446744069414584350), (685, 18446744073709551615), (686, 21474836479), (687,
  8589934592), (688, 17179869190), (689, 12884901900), (690, 18446744069414584338), (691,
  4294967295), (692, 0), (693, 4294967308), (694, 4294967320), (695, 18446744069414584356), (699,
  4294967314), (700, 17179869226), (701, 8589934616), (702, 17179869214), (703, 12884901924), (704,
  18446744069414584362), (705, 18446744073709551615), (706, 18446744073709551615), (707,
  18446744073709551615), (708, 18446744073709551615), (709, 18446744073709551615), (710,
  18446744073709551615), (711, 18446744073709551615), (715, 4294967295), (716,
  18446744069414584326), (717, 18446744073709551615), (718, 18446744073709551615), (719,
  4294967295), (720, 0), (721, 12), (722, 17179869202), (723, 8589934592), (724, 17179869190),
  (725, 12884901900), (726, 18446744069414584338), (728, 21474836479), (729, 12884901912)])

@[expose] noncomputable def shard6Memo : UCallMemo :=
  { fnId := 246, args := shard6Args, memIn := shard6In,
    rets := shard6Rets, memOut := shard6Out }

private theorem shard6_eval :
    interpUMemo 3 cdclUTbl [] 120 []
      (pushListRev shard6Args []) uf_246 shard6In =
      some (shard6Rets, shard6Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_substitute` (shard 6, `9014` IR steps). -/
theorem shard6_run :
    USlabRun kissatModule "kissat_substitute" [i64] [i64]
      shard6Args shard6In shard6Rets shard6Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 246)
    (fun _ h => by cases h) rfl rfl shard6_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
