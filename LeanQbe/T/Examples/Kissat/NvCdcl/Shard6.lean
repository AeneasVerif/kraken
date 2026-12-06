/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 6: `kissat_resume_sparse_nosort` (`5691` IR steps)

Kernel-checked `USlabRun` shard (fuel `125`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard6Args : List Nat :=
  [6488]

@[expose] def shard6Rets : List Nat := [1]

@[expose] def shard6In : WSlab :=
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
  4182) .zero (.leaf 250)) (.node (.leaf 126) (.leaf 48) (.leaf 69) (.leaf 7640) (.leaf 7664)
  (.leaf 7720) (.leaf 7736) (.leaf 7752)) (.node (.leaf 7944) (.leaf 8552) (.leaf 9552) (.leaf
  10056) (.leaf 7784) .zero .zero .zero)) (.node (.node (.leaf 1000) (.leaf 4294967295) .zero .zero
  (.leaf 7800) (.leaf 7816) (.leaf 8136) (.leaf 7672)) (.node (.leaf 8184) (.leaf 7832) .zero
  (.leaf 4607182418800017408) (.leaf 4) .zero .zero (.leaf 1024)) (.node (.leaf 1048576) (.leaf
  1024) (.leaf 1) (.leaf 1) .zero .zero .zero .zero) (.node (.leaf 7768) (.leaf 7864) (.leaf 7880)
  (.leaf 7896) (.leaf 7680) (.leaf 7688) (.leaf 8016) (.leaf 7848)) (.node (.leaf 10152) (.leaf
  8216) (.leaf 42) (.leaf 8) .zero (.leaf 20) .zero (.leaf 4294967295)) (.node (.leaf 8) .zero
  .zero .zero (.leaf 1) .zero .zero .zero) (.node .zero .zero .zero (.leaf 1000) .zero .zero .zero
  .zero) (.node (.leaf 2) (.leaf 2) (.leaf 3) (.leaf 3) .zero .zero (.leaf 1000) .zero)) (.node
  (.node (.leaf 1000) .zero (.leaf 2) (.leaf 6) .zero (.leaf 1) .zero (.leaf 4607182418800017408))
  (.node .zero (.leaf 4607182418800017408) .zero (.leaf 3) (.leaf 3) .zero (.leaf 3) (.leaf 7704))
  (.node (.leaf 7656) (.leaf 7992) (.leaf 8160) (.leaf 7912) (.leaf 7928) (.leaf 8040) (.leaf 8064)
  (.leaf 8088)) (.node (.leaf 8112) (.leaf 7648) (.leaf 7696) (.leaf 10320) .zero .zero (.leaf
  10320) .zero) (.node (.leaf 8472) (.leaf 11400714819323198481) (.leaf 100) .zero .zero (.leaf
  8810) (.leaf 1) (.leaf 44051)) (.node .zero .zero (.leaf 1) .zero .zero .zero .zero .zero) .zero
  .zero) (.node (.node .zero .zero (.leaf 65793) (.leaf 4917737555065) (.leaf 1145) .zero .zero
  (.leaf 18446744073709551615)) (.node (.leaf 4294967295) (.leaf 12884901892) .zero (.leaf
  4294967298) .zero (.leaf 12884901889) (.leaf 5) .zero) (.node .zero (.leaf 18446744073709551615)
  (.leaf 4294967295) .zero .zero .zero .zero (.leaf 4294967295)) (.node (.leaf 1) (.leaf
  8589934593) (.leaf 4294967295) (.leaf 8589934593) (.leaf 3) .zero (.leaf 1) (.leaf 21474836479))
  (.node (.leaf 18446744069414584323) (.leaf 34359738377) (.leaf 34359738413) (.leaf 34359738369)
  (.leaf 34359738405) (.leaf 34359738391) (.leaf 34359738425) (.leaf 4294967296)) (.node (.leaf
  12884901890) (.leaf 21474836484) (.leaf 2) (.leaf 17179869189) (.leaf 12884901889) .zero .zero
  .zero) (.node .zero .zero .zero .zero .zero .zero (.leaf 4294967296) (.leaf 2)) (.node .zero
  .zero (.leaf 4602678819172646912) (.leaf 4604180019048437078) .zero .zero .zero .zero))) (.node
  (.node .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 6)) (.node .zero .zero
  (.leaf 12884901888) .zero .zero .zero .zero .zero) .zero (.node .zero .zero .zero (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero .zero (.leaf 8589934592) (.leaf 3)
  (.leaf 8589934596)) (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 21474836480) (.leaf
  8589934592) (.leaf 3) (.leaf 12884901892) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf
  21474836480) (.leaf 8589934592) (.leaf 4294967299) (.leaf 8589934596) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 21474836481) (.leaf 8589934592))) (.node (.node (.leaf 4294967299) (.leaf
  12884901892) (.leaf 8589934592) (.leaf 12884901891) (.leaf 21474836481) .zero .zero .zero) .zero
  .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero (.node .zero .zero
  (.leaf 12884901888) (.leaf 12884901888) (.leaf 12884901894) (.leaf 12884901912) (.leaf
  12884901918) (.leaf 12884901888)) (.node (.leaf 12884901894) (.leaf 12884901900) (.leaf
  18446744069414584338) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  17179869183) (.leaf 12884901888) (.leaf 12884901900)) (.node (.leaf 12884901912) (.leaf
  18446744069414584356) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  17179869183) (.leaf 12884901900) (.leaf 12884901906) (.leaf 12884901924))) (.node (.node (.leaf
  12884901930) (.leaf 12884901912) (.leaf 12884901918) (.leaf 12884901924) (.leaf
  18446744069414584362) (.leaf 18446744073709551615) (.leaf 17179869183) (.leaf 12884901894))
  (.node (.leaf 12884901906) (.leaf 12884901918) (.leaf 18446744069414584362) (.leaf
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

@[expose] def shard6Out : WSlab :=
  (shard6In.patchWords [(306, 49), (357, 16), (426, 0), (482, 34359738405), (483, 17179869185),
  (484, 17179869217), (485, 34359738387), (486, 0), (490, 17179869186), (491, 3), (682, 0), (683,
  4294967302), (684, 18446744069414584350), (685, 18446744073709551615), (686, 21474836479), (687,
  8589934592), (688, 17179869190), (691, 4294967295), (692, 0), (693, 4294967308), (694,
  4294967320), (695, 18446744069414584356), (696, 18446744073709551615), (697,
  18446744073709551615), (698, 4294967295), (699, 4294967314), (700, 17179869226), (701,
  8589934616), (702, 17179869214), (704, 18446744069414584362), (705, 18446744073709551615), (706,
  18446744073709551615), (707, 18446744073709551615), (708, 18446744073709551615), (710,
  18446744073709551615), (711, 18446744073709551615), (712, 18446744073709551615), (713,
  18446744073709551615), (714, 18446744073709551615), (716, 18446744073709551615), (717,
  18446744073709551615), (718, 4294967295), (719, 18446744069414584326), (720,
  18446744073709551615), (721, 18446744073709551615), (722, 4294967295), (723, 0), (724, 12), (725,
  17179869202), (726, 8589934592), (727, 17179869190), (728, 12884901900), (729,
  18446744069414584338), (730, 18446744073709551615), (731, 17179869183)])

@[expose] def shard6Memo : UCallMemo :=
  { fnId := 258, args := shard6Args, memIn := shard6In,
    rets := shard6Rets, memOut := shard6Out }

private theorem shard6_eval :
    interpUMemo 3 cdclUTbl [] 125 []
      (pushListRev shard6Args []) uf_258 shard6In =
      some (shard6Rets, shard6Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_resume_sparse_nosort` (shard 6, `5691` IR steps). -/
theorem shard6_run :
    USlabRun kissatModule "kissat_resume_sparse_nosort" [i64] [i64]
      shard6Args shard6In shard6Rets shard6Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 258)
    (fun _ h => by cases h) rfl rfl shard6_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
