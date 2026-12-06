/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 10: `kissat_lucky` (`14840` IR steps)

Kernel-checked `USlabRun` shard (fuel `177`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard10Args : List Nat :=
  [6488]

@[expose] def shard10Rets : List Nat := [0]

@[expose] def shard10In : WSlab :=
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
  (.leaf 3) (.leaf 8) (.leaf 4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 63)
  (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf
  8552) (.leaf 9552) (.leaf 10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000)
  (.leaf 4294967295) .zero .zero (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf
  8184) (.leaf 7832) .zero (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node
  (.leaf 1048576) (.leaf 1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768)
  (.leaf 7864) (.leaf 7880) (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848))
  (.node (.leaf 10152) (.leaf 8216) (.leaf 42) (.leaf 8) .zero (.leaf 30) .zero (.leaf 4294967295))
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
  (.node (.leaf 18446744069414584323) (.leaf 34359738387) (.leaf 34359738419) (.leaf 17179869189)
  (.leaf 17179869231) (.leaf 34359738401) .zero (.leaf 4294967296)) (.node (.leaf 12884901890)
  (.leaf 21474836484) (.leaf 17179869192) (.leaf 3) (.leaf 12884901889) (.leaf 5) .zero .zero)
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
  (.leaf 18446744069414584320) (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967302)
  (.leaf 18446744069414584350) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836479) (.leaf 8589934592)
  (.leaf 17179869190) (.leaf 12884901900) (.leaf 18446744069414584338)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero (.leaf 4294967308)
  (.leaf 4294967320) (.leaf 18446744069414584356) (.leaf 18446744073709551615))) (.node (.node
  (.leaf 18446744073709551615) (.leaf 4294967295) (.leaf 4294967314) (.leaf 17179869226) (.leaf
  8589934616) (.leaf 17179869214) (.leaf 12884901924) (.leaf 18446744069414584362)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 17179869183) (.leaf 12884901924) (.leaf 12884901900) (.leaf
  12884901906) (.leaf 12884901924) (.leaf 42) .zero) (.node .zero (.leaf 4) (.leaf 17179869184)
  (.leaf 103079215105) (.leaf 8589934593) (.leaf 4294967326) (.leaf 180388626435) .zero) .zero
  .zero) .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard10Out : WSlab :=
  (shard10In.patchWords [(40, 176), (306, 105), (320, 976), (321, 30), (357, 72), (365, 2), (481,
  34359738457), (482, 34359738465), (483, 34359738373), (484, 34359738433), (485, 33), (486, 73),
  (502, 4294967296), (503, 2), (559, 17179869186), (565, 17179869187), (570, 8589934595), (571,
  17179869185), (576, 12884901891), (577, 17179869185), (684, 25769803775), (685, 21474836486),
  (686, 17179869214), (687, 24), (688, 18446744069414584320), (691, 18446744073709551615), (692,
  18446744073709551615), (693, 18446744073709551615), (694, 18446744073709551615), (695,
  18446744073709551615), (698, 18446744073709551615), (699, 18446744073709551615), (700,
  18446744073709551615), (701, 18446744073709551615), (702, 18446744073709551615), (705,
  18446744073709551615), (706, 18446744073709551615), (707, 18446744073709551615), (708,
  18446744073709551615), (709, 18446744073709551615), (710, 18446744073709551615), (711,
  18446744073709551615), (714, 25769803775), (715, 21474836498), (716, 17179869226), (717, 36),
  (718, 18446744069414584332), (726, 21474836479), (727, 17179869196), (728, 8589934592), (729,
  12884901894), (730, 8589934610), (731, 12884901912), (732, 8589934628), (733, 12884901918), (734,
  18446744069414584362), (745, 8589934592), (746, 6), (747, 77309411331)])

@[expose] def shard10Memo : UCallMemo :=
  { fnId := 208, args := shard10Args, memIn := shard10In,
    rets := shard10Rets, memOut := shard10Out }

private theorem shard10_eval :
    interpUMemo 3 cdclUTbl [] 177 []
      (pushListRev shard10Args []) uf_208 shard10In =
      some (shard10Rets, shard10Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 10, `14840` IR steps). -/
theorem shard10_run :
    USlabRun kissatModule "kissat_lucky" [i64] [i64]
      shard10Args shard10In shard10Rets shard10Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 208)
    (fun _ h => by cases h) rfl rfl shard10_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
