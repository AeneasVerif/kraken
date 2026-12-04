/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 1: `kissat_lucky` (`15542` IR steps)

Kernel-checked `USlabRun` shard (fuel `176`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard1Args : List Nat :=
  [6488]

@[expose] def shard1Rets : List Nat := [0]

@[expose] def shard1In : WSlab :=
  ({ base := 4096, depth := 4, len := 6230, tree := (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2320233632686475832) (.leaf 3687639069546842672) (.leaf
  2319966374334181408) (.leaf 3615581470844788787) (.leaf 3543499683625381152) (.leaf
  3245459396328698400) (.leaf 3467827981981982769)) (.node (.leaf 3683999664584076554) (.leaf
  3615581471429505056) (.leaf 11201814932768) (.leaf 5563713847938078769) (.leaf
  9223372036854775808) .zero .zero .zero) (.node .zero (.leaf 4607182418800017408) (.leaf
  4607182418800017408) (.leaf 2) (.leaf 2) (.leaf 6) (.leaf 6) .zero) (.node (.leaf 2) .zero .zero
  .zero .zero .zero .zero .zero) .zero .zero .zero .zero) .zero .zero .zero (.node .zero .zero
  .zero .zero .zero (.node .zero .zero .zero (.leaf 3) (.leaf 8) (.leaf 4182) .zero (.leaf 252))
  (.node (.leaf 128) (.leaf 48) (.leaf 33) (.leaf 7640) (.leaf 7664) (.leaf 7720) (.leaf 7736)
  (.leaf 7752)) (.node (.leaf 7944) (.leaf 8536) (.leaf 9544) (.leaf 10056) (.leaf 7784) .zero
  .zero .zero)) (.node (.node (.leaf 1024) (.leaf 4294967295) .zero .zero (.leaf 7800) (.leaf
  7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184) (.leaf 7832) .zero (.leaf
  4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf 1048576) (.leaf 1024)
  (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf 7864) (.leaf 7880)
  (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node (.leaf 10152) (.leaf
  8216) (.leaf 42) (.leaf 8) .zero .zero .zero (.leaf 4294967295)) (.node (.leaf 8) .zero .zero
  .zero .zero .zero .zero .zero) (.node .zero .zero .zero (.leaf 1000) .zero .zero .zero .zero)
  (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf 1000) .zero)) (.node (.node
  (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf 4607182418800017408)) (.node
  .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero (.leaf 3) (.leaf 7704)) (.node
  (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928) (.leaf 8040) (.leaf 8064)
  (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf 10320) .zero .zero (.leaf
  10320) .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf 100) .zero .zero (.leaf
  2000) .zero (.leaf 5000)) .zero .zero .zero) (.node (.node .zero .zero (.leaf 65793) (.leaf
  8766028253177) (.leaf 2041) .zero .zero (.leaf 18446744073709551615)) (.node (.leaf 4294967295)
  .zero .zero .zero .zero (.leaf 12884901889) (.leaf 5) .zero) (.node .zero (.leaf
  18446744073709551615) (.leaf 4294967295) .zero .zero .zero .zero (.leaf 4294967295)) (.node
  (.leaf 1) (.leaf 8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3) .zero .zero (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 34359738369) (.leaf
  34359738385) (.leaf 34359738377) (.leaf 34359738393) .zero .zero (.leaf 4294967296)) (.node
  (.leaf 12884901890) (.leaf 21474836484) (.leaf 8589934592) (.leaf 12884901889) .zero .zero .zero
  .zero) .zero (.node .zero .zero (.leaf 4602678819172646912) (.leaf 4604180019048437078) .zero
  .zero .zero .zero))) (.node (.node .zero .zero (.node .zero .zero (.leaf 12884901888) .zero
  .zero .zero .zero .zero) .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 8589934592) (.leaf 3) (.leaf 17179869186) (.leaf 8589934592) (.leaf
  3)) (.node (.leaf 21474836482) (.leaf 8589934592) (.leaf 3) (.leaf 17179869187) (.leaf
  8589934592) (.leaf 3) (.leaf 21474836483) (.leaf 8589934592)) (.node (.leaf 4294967299) (.leaf
  17179869186) (.leaf 8589934592) (.leaf 4294967299) (.leaf 21474836482) (.leaf 8589934592) (.leaf
  4294967299) (.leaf 17179869187))) (.node (.node (.leaf 8589934592) (.leaf 4294967299) (.leaf
  21474836483) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) (.node
  .zero .zero .zero .zero .zero (.node .zero (.leaf 8589934592) (.leaf 8589934592) (.leaf
  12884901894) (.leaf 12884901900) (.leaf 18) .zero (.leaf 4294967302)) (.node (.leaf 4294967320)
  (.leaf 8589934622) (.leaf 8589934616) (.leaf 12884901918) (.leaf 12884901924) (.leaf 42) (.leaf
  12) (.leaf 4294967314)) (.node (.leaf 4294967332) (.leaf 4294967338) (.leaf 8589934622) (.leaf
  8589934616) (.leaf 12884901918) (.leaf 12884901924) (.leaf 42) (.leaf 12))) (.node (.node (.leaf
  4294967314) (.leaf 4294967332) (.leaf 18446744069414584362) (.leaf 18446744073709551615) (.leaf
  4294967295) .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard1Out : WSlab :=
  (shard1In.patchWords [(40, 88), (306, 93), (320, 1000), (321, 30), (357, 60), (365, 2), (457,
  12884901892), (459, 4294967298), (478, 1), (479, 21474836479), (480, 18446744069414584323),
  (481, 34359738437), (482, 34359738445), (483, 17179869193), (484, 17179869209), (485,
  34359738453), (486, 53), (502, 4294967296), (503, 2), (557, 8589934596), (559, 8589934595),
  (560, 21474836480), (563, 12884901892), (565, 12884901891), (566, 21474836480), (569,
  8589934596), (571, 8589934595), (572, 21474836481), (575, 12884901892), (577, 12884901891),
  (578, 21474836481), (681, 18446744069414584320), (682, 18446744073709551615), (683,
  18446744073709551615), (684, 18446744073709551615), (685, 4294967295), (686, 4294967302), (687,
  18446744069414584350), (688, 18446744073709551615), (689, 18446744073709551615), (690,
  18446744073709551615), (691, 18446744073709551615), (692, 18446744073709551615), (693,
  4294967295), (694, 4294967314), (695, 18446744069414584362), (696, 18446744073709551615), (697,
  18446744073709551615), (698, 18446744073709551615), (699, 18446744073709551615), (700,
  18446744073709551615), (701, 18446744073709551615), (702, 18446744073709551615), (703,
  18446744073709551615), (704, 18446744073709551615), (705, 18446744073709551615), (706,
  18446744073709551615), (708, 18446744073709551615), (709, 18446744073709551615), (710,
  18446744073709551615), (711, 18446744073709551615), (712, 18446744073709551615), (713,
  18446744073709551615), (714, 18446744073709551615), (715, 12884901887), (716, 12884901888),
  (717, 8589934604), (718, 12884901894), (719, 8589934610), (720, 12884901912), (721, 8589934628),
  (722, 12884901918), (723, 42), (724, 4294967308), (725, 36), (726, 4294967296), (727, 24), (745,
  4), (746, 17179869184), (747, 103079215105), (748, 8589934593), (749, 4294967326), (750,
  180388626435)])

@[expose] def shard1Memo : UCallMemo :=
  { fnId := 198, args := shard1Args, memIn := shard1In,
    rets := shard1Rets, memOut := shard1Out }

private theorem shard1_eval :
    interpUMemo 3 cdclUTbl [] 176 []
      (pushListRev shard1Args []) uf_198 shard1In =
      some (shard1Rets, shard1Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 1, `15542` IR steps). -/
theorem shard1_run :
    USlabRun kissatModule "kissat_lucky" [i64] [i64]
      shard1Args shard1In shard1Rets shard1Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 198)
    (fun _ h => by cases h) rfl rfl shard1_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
