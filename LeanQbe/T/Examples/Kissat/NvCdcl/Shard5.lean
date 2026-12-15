/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 5: `kissat_enter_dense_mode` (`7461` IR steps)

Kernel-checked `USlabRun` shard (fuel `240`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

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

end

end LeanQbe.T.Examples.Kissat.NvCdcl
