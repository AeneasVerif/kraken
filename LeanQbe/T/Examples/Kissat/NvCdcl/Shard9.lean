/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 9: `kissat_lucky_scan` (`5312` IR steps)

Kernel-checked `USlabRun` shard (fuel `142`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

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

end

end LeanQbe.T.Examples.Kissat.NvCdcl
