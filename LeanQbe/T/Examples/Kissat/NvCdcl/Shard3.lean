/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard1
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard2
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 3: `kissat_lucky` (`11881` IR steps)

Kernel-checked `USlabRun` shard (fuel `177`, deps `[2]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] noncomputable def shard3Args : List Nat :=
  [6488]

@[expose] noncomputable def shard3Rets : List Nat := [0]

@[expose] noncomputable def shard3In : WSlab :=
shard1Out

@[expose] noncomputable def shard3Out : WSlab :=
  (shard3In.patchWords [(40, 88), (306, 93), (320, 1000), (321, 30), (357, 60), (365, 2), (457,
  12884901892), (459, 4294967298), (478, 1), (479, 21474836479), (480, 18446744069414584323), (481,
  34359738437), (482, 34359738445), (483, 17179869193), (484, 17179869209), (485, 34359738453),
  (486, 53), (502, 4294967296), (503, 2), (559, 8589934596), (561, 8589934595), (562, 21474836480),
  (565, 12884901892), (567, 12884901891), (568, 21474836480), (571, 8589934596), (573, 8589934595),
  (574, 21474836481), (577, 12884901892), (579, 12884901891), (580, 21474836481), (682,
  18446744069414584320), (683, 18446744073709551615), (684, 18446744073709551615), (685,
  18446744073709551615), (686, 4294967295), (687, 4294967302), (688, 18446744069414584350), (689,
  18446744073709551615), (690, 18446744073709551615), (691, 18446744073709551615), (692,
  18446744073709551615), (693, 18446744073709551615), (694, 4294967295), (695, 4294967314), (696,
  18446744069414584362), (697, 18446744073709551615), (698, 18446744073709551615), (699,
  18446744073709551615), (700, 18446744073709551615), (701, 18446744073709551615), (702,
  18446744073709551615), (703, 18446744073709551615), (704, 18446744073709551615), (705,
  18446744073709551615), (706, 18446744073709551615), (707, 18446744073709551615), (709,
  18446744073709551615), (710, 18446744073709551615), (711, 18446744073709551615), (712,
  18446744073709551615), (713, 18446744073709551615), (714, 18446744073709551615), (715,
  18446744073709551615), (716, 12884901887), (717, 12884901888), (718, 8589934604), (719,
  12884901894), (720, 8589934610), (721, 12884901912), (722, 8589934628), (723, 12884901918), (724,
  42), (725, 4294967308), (726, 36), (727, 4294967296), (728, 24), (745, 4), (746, 17179869184),
  (747, 103079215105), (748, 8589934593), (749, 4294967326), (750, 180388626435)])

@[expose] noncomputable def shard3Memo : UCallMemo :=
  { fnId := 206, args := shard3Args, memIn := shard3In,
    rets := shard3Rets, memOut := shard3Out }

private theorem shard3_eval :
    interpUMemo 3 cdclUTbl [shard2Memo] 177 []
      (pushListRev shard3Args []) uf_206 shard3In =
      some (shard3Rets, shard3Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_lucky` (shard 3, `11881` IR steps). -/
theorem shard3_run :
    USlabRun kissatModule "kissat_lucky" [i64] [i64]
      shard3Args shard3In shard3Rets shard3Out :=
by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles
    (cache := [shard2Memo]) (fnId := 206)
    ?_ rfl rfl shard3_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  · cases hsig; exact shard2_run

end

end LeanQbe.T.Examples.Kissat.NvCdcl
