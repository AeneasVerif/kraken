/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard5
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard6
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard7
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 8: `kissat_probe` (`10787` IR steps)

Kernel-checked `USlabRun` shard (fuel `247`, deps `[5, 6, 7]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard8Args : List Nat :=
  [6488, 1]

@[expose] def shard8Rets : List Nat := [1]

@[expose] def shard8In : WSlab :=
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

@[expose] def shard8Out : WSlab :=
  (shard8In.patchWords [(28, 1), (29, 1), (32, 1), (33, 1), (36, 1125899906842625), (306, 63),
  (321, 4294967295), (357, 30), (365, 0), (422, 1), (441, 22), (481, 34359738387), (482,
  34359738419), (483, 17179869189), (484, 17179869231), (485, 34359738401), (486, 0), (490,
  17179869192), (491, 3), (492, 12884901889), (493, 5), (496, 5), (502, 0), (503, 0), (684,
  4294967295), (685, 4294967302), (686, 18446744069414584350), (687, 18446744073709551615), (688,
  18446744073709551615), (691, 21474836479), (692, 8589934592), (693, 17179869190), (694,
  12884901900), (695, 18446744069414584338), (696, 18446744073709551615), (698, 4294967295), (699,
  0), (700, 4294967308), (701, 4294967320), (702, 18446744069414584356), (705, 4294967295), (706,
  4294967314), (707, 17179869226), (708, 8589934616), (709, 17179869214), (710, 12884901924), (711,
  18446744069414584362), (716, 18446744073709551615), (717, 18446744073709551615), (718,
  18446744073709551615), (719, 18446744073709551615), (720, 18446744073709551615), (721,
  18446744073709551615), (722, 18446744073709551615), (723, 18446744073709551615), (724,
  18446744073709551615), (725, 18446744073709551615), (726, 18446744073709551615), (727,
  18446744073709551615), (728, 18446744073709551615), (729, 18446744073709551615), (730,
  18446744073709551615), (731, 18446744073709551615), (732, 18446744073709551615), (733,
  18446744073709551615), (734, 18446744073709551615), (735, 18446744073709551615), (736,
  18446744073709551615), (737, 17179869183), (738, 12884901924), (739, 12884901900), (740,
  12884901906), (741, 12884901924), (742, 42)])

@[expose] def shard8Memo : UCallMemo :=
  { fnId := 434, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 3 cdclUTbl [shard5Memo, shard6Memo, shard7Memo] 247 []
      (pushListRev shard8Args []) uf_434 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_probe` (shard 8, `10787` IR steps). -/
theorem shard8_run :
    USlabRun kissatModule "kissat_probe" [i64, .bool] [i64]
      shard8Args shard8In shard8Rets shard8Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard5Memo, shard6Memo, shard7Memo]) (fnId := 434)
    ?_ rfl rfl shard8_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard5_run
  · cases hsig; exact shard6_run
  · cases hsig; exact shard7_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
