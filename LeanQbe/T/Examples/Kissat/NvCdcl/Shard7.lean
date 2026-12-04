/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 7: `kissat_lucky` (`14800` IR steps)

Kernel-checked `USlabRun` shard (fuel `176`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard7Args : List Nat :=
  [6488]

@[expose] def shard7Rets : List Nat := [0]

@[expose] def shard7In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) .zero
  .zero .zero) (.node (.leaf 88) .zero .zero .zero .zero .zero .zero .zero) .zero .zero) .zero
  .zero .zero (.node .zero .zero .zero .zero .zero (.node .zero .zero .zero (.leaf 3) (.leaf 8)
  (.leaf 4182) .zero (.leaf 252)) (.node (.leaf 128) (.leaf 48) (.leaf 49) (.leaf 7640) (.leaf
  7664) (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf 8536) (.leaf 9544)
  (.leaf 10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000) (.leaf 4294967295)
  .zero .zero (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184) (.leaf
  7832) .zero (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf
  7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node
  (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero (.leaf 16) .zero (.leaf 4294967295))
  (.node (.leaf 8) .zero .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf
  1000) .zero .zero .zero .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf
  1000) .zero)) (.node (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf
  4607182418800017408)) (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero
  (.leaf 3) (.leaf 7704)) (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928)
  (.leaf 8040) (.leaf 8064) (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf
  10320) .zero .zero (.leaf 10320) .zero) (.node (.leaf 8472) .zero (.leaf 100) .zero .zero (.leaf
  8810) (.leaf 1) (.leaf 44051)) .zero .zero .zero) (.node (.node .zero .zero (.leaf 65793) (.leaf
  8766028253177) (.leaf 2041) .zero .zero (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  (.leaf 12884901892) .zero (.leaf 4294967298) .zero (.leaf 12884901889) (.leaf 5) .zero) (.node
  .zero (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero (.leaf
  4294967295)) (.node (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3)
  .zero (.leaf 1) (.leaf 21474836479)) (.node (.leaf 18446744069414584323) (.leaf 34359738377)
  (.leaf 34359738405) (.leaf 17179869185) (.leaf 17179869217) (.leaf 34359738387) .zero (.leaf
  4294967296)) (.node (.leaf 12884901890) (.leaf 21474836484) (.leaf 17179869186) (.leaf 3) (.leaf
  18446744073709551615) .zero .zero .zero) (.node .zero .zero .zero .zero .zero .zero (.leaf
  4294967296) (.leaf 2)) (.node .zero .zero (.leaf 4602678819172646912) (.leaf
  4604180019048437078) .zero .zero .zero .zero))) (.node (.node .zero .zero (.node .zero .zero
  (.leaf 12884901888) .zero .zero .zero .zero .zero) .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 8589934592) (.leaf 3) (.leaf
  8589934596) (.leaf 8589934592) (.leaf 8589934595)) (.node (.leaf 21474836480) (.leaf 8589934592)
  (.leaf 3) (.leaf 12884901892) (.leaf 8589934592) (.leaf 12884901891) (.leaf 21474836480) (.leaf
  8589934592)) (.node (.leaf 4294967299) (.leaf 8589934596) (.leaf 8589934592) (.leaf 8589934595)
  (.leaf 21474836481) (.leaf 8589934592) (.leaf 4294967299) (.leaf 12884901892))) (.node (.node
  (.leaf 8589934592) (.leaf 12884901891) (.leaf 21474836481) .zero .zero .zero .zero .zero) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.node .zero .zero
  (.leaf 4294967302) (.leaf 18446744069414584350) (.leaf 18446744073709551615) (.leaf 21474836479)
  (.leaf 8589934592) (.leaf 17179869190)) (.node (.leaf 12884901900) (.leaf 18446744069414584338)
  (.leaf 4294967295) .zero (.leaf 4294967308) (.leaf 4294967320) (.leaf 18446744069414584356)
  (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf
  4294967314) (.leaf 17179869226) (.leaf 8589934616) (.leaf 17179869214) (.leaf 12884901924)
  (.leaf 18446744069414584362))) (.node (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  4294967295) (.leaf 18446744069414584326) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 4294967295) .zero (.leaf 12) (.leaf 17179869202) (.leaf 8589934592)
  (.leaf 17179869190) (.leaf 12884901900)) (.node (.leaf 18446744069414584338) (.leaf
  18446744073709551615) (.leaf 17179869183) (.leaf 12884901888) (.leaf 12884901900) (.leaf
  12884901912) (.leaf 12884901924) (.leaf 12884901912)) (.node (.leaf 12884901918) (.leaf
  12884901924) (.leaf 12884901900) (.leaf 12884901906) (.leaf 12884901924) (.leaf 42) .zero .zero)
  (.node .zero (.leaf 4) (.leaf 17179869184) (.leaf 103079215105) (.leaf 8589934593) (.leaf
  4294967326) (.leaf 180388626435) .zero) .zero .zero) .zero .zero .zero .zero) .zero .zero .zero
  .zero .zero .zero) } : WSlab)

@[expose] def shard7Out : WSlab :=
  (shard7In.patchWords [(40, 176), (306, 91), (320, 976), (321, 30), (357, 58), (365, 2), (481,
  34359738443), (482, 34359738451), (483, 34359738369), (484, 34359738419), (485, 19), (486, 59),
  (557, 17179869186), (563, 17179869187), (568, 8589934595), (569, 17179869185), (574,
  12884901891), (575, 17179869185), (681, 21474836480), (682, 21474836486), (683, 17179869214),
  (684, 24), (685, 18446744069414584320), (686, 18446744073709551615), (687,
  18446744073709551615), (688, 18446744073709551615), (689, 18446744073709551615), (690,
  18446744073709551615), (691, 18446744073709551615), (692, 18446744073709551615), (693,
  18446744073709551615), (694, 18446744073709551615), (697, 18446744073709551615), (698,
  18446744073709551615), (699, 18446744073709551615), (700, 18446744073709551615), (701,
  18446744073709551615), (702, 18446744073709551615), (703, 18446744073709551615), (706,
  25769803775), (707, 21474836498), (708, 17179869226), (709, 36), (710, 18446744069414584332),
  (717, 18446744073709551615), (718, 21474836479), (719, 17179869196), (720, 8589934592), (721,
  12884901894), (722, 8589934610), (723, 12884901912), (724, 8589934628), (725, 12884901918),
  (726, 17179869226), (745, 8589934592), (746, 6), (747, 77309411331)])

@[expose] def shard7Memo : UCallMemo :=
  { fnId := 198, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 3 cdclUTbl [] 176 []
      (pushListRev shard7Args []) uf_198 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 7, `14800` IR steps). -/
theorem shard7_run :
    USlabRun kissatModule "kissat_lucky" [i64] [i64]
      shard7Args shard7In shard7Rets shard7Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 198)
    (fun _ h => by cases h) rfl rfl shard7_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
