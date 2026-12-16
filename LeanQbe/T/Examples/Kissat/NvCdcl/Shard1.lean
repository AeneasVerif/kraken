/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 1: `kissat_parse_dimacs_body` (`12736` IR steps)

Kernel-checked `USlabRun` shard (fuel `131`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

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

end

end LeanQbe.T.Examples.Kissat.NvCdcl
