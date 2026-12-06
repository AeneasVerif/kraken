/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard6
import LeanQbe.T.FlatLemmas

/-!
# `3v8c` CDCL Checkpointed Shard 7: `kissat_substitute` (`8284` IR steps)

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
  (shard7In.patchWords [(36, 1125899906842624), (306, 111), (357, 78), (441, 22), (481,
  34359738435), (482, 34359738467), (483, 17179869237), (484, 17179869279), (485, 34359738449),
  (490, 17179869192), (493, 5), (496, 5), (502, 0), (503, 0), (682, 18446744069414584320), (683,
  18446744073709551615), (684, 18446744073709551615), (686, 18446744073709551615), (687,
  18446744073709551615), (688, 18446744073709551615), (689, 18446744073709551615), (690,
  18446744073709551615), (691, 18446744073709551615), (692, 18446744073709551615), (693,
  18446744073709551615), (694, 18446744073709551615), (695, 18446744073709551615), (698,
  18446744073709551615), (699, 18446744073709551615), (700, 18446744073709551615), (701,
  18446744073709551615), (702, 18446744073709551615), (703, 18446744073709551615), (704,
  18446744073709551615), (708, 4294967295), (709, 4294967302), (710, 18446744069414584350), (715,
  21474836479), (716, 8589934592), (717, 17179869190), (718, 12884901900), (719,
  18446744069414584338), (724, 4294967308), (725, 4294967320), (726, 18446744069414584356), (727,
  18446744073709551615), (728, 18446744073709551615), (729, 4294967295), (730, 4294967314), (731,
  17179869226), (732, 8589934616), (733, 17179869214), (734, 12884901924), (735,
  18446744069414584362), (736, 18446744073709551615), (737, 17179869183)])

@[expose] def shard7Memo : UCallMemo :=
  { fnId := 252, args := shard7Args, memIn := shard7In,
    rets := shard7Rets, memOut := shard7Out }

private theorem shard7_eval :
    interpUMemo 3 cdclUTbl [] 120 []
      (pushListRev shard7Args []) uf_252 shard7In =
      some (shard7Rets, shard7Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_substitute` (shard 7, `8284` IR steps). -/
theorem shard7_run :
    USlabRun kissatModule "kissat_substitute" [i64] [i64]
      shard7Args shard7In shard7Rets shard7Out :=
  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := 252)
    (fun _ h => by cases h) rfl rfl shard7_eval

end

end LeanQbe.T.Examples.Kissat.NvCdcl
