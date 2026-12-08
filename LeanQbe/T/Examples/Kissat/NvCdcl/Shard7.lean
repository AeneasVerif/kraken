/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard6
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 7: `kissat_substitute` (`8926` IR steps)

Kernel-checked `USlabRun` shard (fuel `120`, deps `[]`, `<= std3`, `0` `Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

@[expose] def shard7Args : List Nat :=
  [6488]

@[expose] def shard7Rets : List Nat := [1]

@[expose] def shard7In : WSlab :=
shard6Out

@[expose] def shard7Out : WSlab :=
  (shard7In.patchWords [(36, 1125899906842624), (306, 49), (357, 16), (441, 22), (481,
  34359738377), (482, 34359738405), (483, 17179869185), (484, 17179869217), (485, 34359738387),
  (490, 17179869186), (491, 3), (493, 5), (496, 5), (502, 0), (503, 0), (682, 0), (683,
  4294967302), (684, 18446744069414584350), (685, 18446744073709551615), (686, 21474836479), (687,
  8589934592), (688, 17179869190), (689, 12884901900), (690, 18446744069414584338), (691,
  4294967295), (692, 0), (693, 4294967308), (694, 4294967320), (695, 18446744069414584356), (699,
  4294967314), (700, 17179869226), (701, 8589934616), (702, 17179869214), (703, 12884901924), (704,
  18446744069414584362), (705, 18446744073709551615), (706, 18446744073709551615), (707,
  18446744073709551615), (708, 18446744073709551615), (709, 18446744073709551615), (710,
  18446744073709551615), (711, 18446744073709551615), (715, 4294967295), (716,
  18446744069414584326), (717, 18446744073709551615), (718, 18446744073709551615), (719,
  4294967295), (720, 0), (721, 12), (722, 17179869202), (723, 8589934592), (724, 17179869190),
  (725, 12884901900), (726, 18446744069414584338), (728, 21474836479), (729, 12884901912)])

@[expose] def shard7Memo : UCallMemo :=
  { fnId := 246, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 3 cdclUTbl [] 120 []
      (pushListRev shard7Args []) uf_246 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_substitute` (shard 7, `8926` IR steps). -/
theorem shard7_run :
    USlabRun kissatModule "kissat_substitute" [i64] [i64]
      shard7Args shard7In shard7Rets shard7Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 246)
    (fun _ h => by cases h) rfl rfl shard7_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
