/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard7
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 8: `kissat_search` (`13316` IR steps)

Kernel-checked `USlabRun` shard (fuel `304`, deps `[7]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard8Args : List Nat :=
  [6488]

@[expose] def shard8Rets : List Nat := [20]

@[expose] def shard8In : WSlab := shard7In

@[expose] def shard8Out : WSlab :=
  (shard8In.patchWords [(12, 9223372036854775811), (13, 3), (15, 4539475544231527786), (17,
  4607182148586741918), (23, 5), (24, 4), (40, 176), (306, 93), (317, 3), (318, 2), (320, 970),
  (321, 12), (322, 1), (323, 1), (341, 4), (342, 2), (357, 62), (358, 12), (360, 6), (362, 1),
  (363, 3), (365, 2), (366, 3), (367, 5), (374, 22), (375, 2), (376, 0), (377, 0), (378, 9), (379,
  9), (391, 4606644799009789526), (393, 4607182238656933034), (398, 0), (419, 1), (428, 1), (441,
  3), (442, 3), (443, 2199006544383), (447, 16712191), (451, 8761733285880), (452, 2040), (457,
  8589934597), (458, 1), (461, 21474836482), (471, 8589934593), (472, 4294967295), (473,
  4294967295), (474, 1), (475, 34359738377), (476, 6), (477, 4294967296), (479, 17179869183),
  (480, 18446744069414584322), (481, 25769803851), (482, 34359738451), (483, 34359738369), (484,
  30064771123), (485, 19), (486, 4294967387), (487, 17179869184), (488, 21474836481), (489,
  12884901890), (493, 4294967296), (494, 2), (533, 5564007421553296200), (534, 1), (536,
  4607182418800017408), (538, 4607182418800017408), (540, 4607182418800017408), (542,
  4607182418800017408), (544, 500), (546, 3), (557, 17179869186), (563, 17179869187), (564,
  8590458880), (568, 8589934595), (569, 17179869185), (574, 12884901891), (575, 17179869185),
  (576, 8590458880), (681, 21474836480), (682, 21474836486), (683, 17179869214), (684, 24), (685,
  18446744069414584320), (686, 18446744073709551615), (687, 18446744073709551615), (688,
  18446744073709551615), (689, 18446744073709551615), (690, 18446744073709551615), (691,
  18446744073709551615), (692, 18446744073709551615), (693, 18446744073709551615), (694,
  18446744073709551615), (697, 18446744073709551615), (698, 18446744073709551615), (699,
  18446744073709551615), (700, 18446744073709551615), (701, 18446744073709551615), (702,
  18446744073709551615), (703, 18446744073709551615), (706, 25769803775), (707, 17179869226),
  (708, 36), (709, 9223372058329612300), (717, 18446744073709551615), (718, 21474836479), (719,
  17179869196), (720, 8589934592), (721, 18446744069414584326), (722, 12884901887), (723,
  12884901912), (724, 8589934628), (725, 12884901918), (726, 9223372049739677738), (727,
  17179869183), (745, 8589934592), (746, 6), (747, 77309411331)])

@[expose] def shard8Memo : UCallMemo :=
  { fnId := 418, args := shard8Args, memIn := shard8In,
    rets := shard8Rets, memOut := shard8Out }

private theorem shard8_eval :
    interpUMemo 3 cdclUTbl [shard7Memo] 304 []
      (pushListRev shard8Args []) uf_418 shard8In =
      some (shard8Rets, shard8Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_search` (shard 8, `13316` IR steps). -/
theorem shard8_run :
    USlabRun kissatModule "kissat_search" [i64] [i64]
      shard8Args shard8In shard8Rets shard8Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard7Memo]) (fnId := 418)
    ?_ rfl rfl shard8_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  · cases hsig; exact shard7_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
