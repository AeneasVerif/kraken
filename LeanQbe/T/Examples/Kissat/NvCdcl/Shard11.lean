/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard10
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 11: `kissat_search` (`13815` IR steps)

Kernel-checked `USlabRun` shard (fuel `306`, deps `[10]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard11Args : List Nat :=
  [6488]

@[expose] def shard11Rets : List Nat := [20]

@[expose] def shard11In : WSlab :=
shard10In

@[expose] def shard11Out : WSlab :=
  (shard11In.patchWords [(12, 9223372036854775811), (13, 3), (15, 4539475544231527786), (17,
  4607182148586741918), (23, 5), (24, 4), (40, 176), (306, 107), (317, 2), (318, 1), (320, 970),
  (321, 12), (322, 1), (323, 1), (341, 5), (342, 2), (357, 76), (358, 12), (360, 6), (362, 1),
  (363, 2), (365, 2), (366, 3), (367, 5), (374, 22), (375, 4294967295), (376, 4294967295), (377,
  4294967295), (378, 0), (379, 9), (391, 4606644799009789526), (393, 4607182238656933034), (398,
  0), (419, 1), (427, 1), (428, 1), (441, 3), (442, 3), (443, 2199006544383), (447, 16712191),
  (451, 4913442587768), (452, 1144), (457, 4294967298), (459, 1), (461, 21474836482), (471,
  18446744073709551615), (472, 4294967295), (473, 18446744073709551615), (475, 34359738377), (476,
  6), (479, 17179869183), (480, 18446744069414584322), (481, 25769803865), (482, 34359738465),
  (483, 34359738373), (484, 30064771137), (485, 33), (486, 4294967401), (487, 17179869184), (488,
  21474836481), (489, 12884901890), (493, 4294967296), (494, 2), (502, 4294967296), (503, 2), (533,
  5564007421553296200), (534, 1), (536, 4607182418800017408), (538, 4607182418800017408), (540,
  4607182418800017408), (542, 4607182418800017408), (544, 500), (559, 17179869186), (565,
  17179869187), (566, 8590458880), (570, 8589934595), (571, 17179869185), (576, 12884901891), (577,
  17179869185), (578, 8590458880), (684, 25769803775), (685, 21474836486), (686, 17179869214),
  (687, 24), (688, 18446744069414584320), (691, 18446744073709551615), (692, 18446744073709551615),
  (693, 18446744073709551615), (694, 18446744073709551615), (695, 18446744073709551615), (698,
  18446744073709551615), (699, 18446744073709551615), (700, 18446744073709551615), (701,
  18446744073709551615), (702, 18446744073709551615), (705, 18446744073709551615), (706,
  18446744073709551615), (707, 18446744073709551615), (708, 18446744073709551615), (709,
  18446744073709551615), (710, 18446744073709551615), (711, 18446744073709551615), (714,
  25769803775), (715, 17179869226), (716, 36), (717, 9223372058329612300), (726, 21474836479),
  (727, 17179869196), (728, 8589934592), (729, 18446744069414584326), (730, 12884901887), (731,
  12884901912), (732, 8589934628), (733, 12884901918), (734, 9223372049739677738), (745,
  8589934592), (746, 6), (747, 77309411331)])

@[expose] def shard11Memo : UCallMemo :=
  { fnId := 451, args := shard11Args, memIn := shard11In,
    rets := shard11Rets, memOut := shard11Out }

private theorem shard11_eval :
    interpUMemo 3 cdclUTbl [shard10Memo] 306 []
      (pushListRev shard11Args []) uf_451 shard11In =
      some (shard11Rets, shard11Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_search` (shard 11, `13815` IR steps). -/
theorem shard11_run :
    USlabRun kissatModule "kissat_search" [i64] [i64]
      shard11Args shard11In shard11Rets shard11Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard10Memo]) (fnId := 451)
    ?_ rfl rfl shard11_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  · cases hsig; exact shard10_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
