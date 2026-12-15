/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 2: `kissat_lucky_scan` (`4468` IR steps)

Kernel-checked `USlabRun` shard (fuel `90`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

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

end

end LeanQbe.T.Examples.Kissat.NvCdcl
