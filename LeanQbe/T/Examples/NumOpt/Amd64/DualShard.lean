/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg
public import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenDualShardUnit` (`44` fns, `3` exports)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenDualShardReal : Realization byteSem bwenDualShardUnit` (`@[native_realization]`).
- `bwenDualShardWorkerX64_spec`, `bwenDualShardReduceX64_spec`, `bwenDualShardSingleX64_spec`:
  closed host-free x86-64 `CodeImage.Spec` under `byteSem` for all 3 entrypoints.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShard

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt

public abbrev dualShardExports : List Sym :=
  ["bwen_dual_shard_worker_bytes", "bwen_dual_shard_reduce_bytes",
   "bwen_dual_shard_check_single_bytes"]

public theorem bwenDualShardImg_ok : ImageOk bwenDualShardImg dualShardExports :=
  ImageOk.of_checkValidNat bwenDualShardImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenDualShardUnit` (`44` fns, `abiClean`,
`<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenDualShardReal :
    Realization byteSem bwenDualShardUnit :=
  realizeLinked_inlinePlan bwenDualShardUnit dualShardInlPlan bwenDualShardCert (by decide)
    bwenDualShardImg dualShardExports bwenDualShardImg_ok
    bwenDualShardImg.hostOf bwenDualShardImg.loaded
    bwenDualShard_abiClean bwenDualShard_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_dual_shard_worker_bytes`. -/
public theorem bwenDualShardWorkerX64_spec (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardImg.Spec byteSem (bwenDualShardDom workLen outLen)
      "bwen_dual_shard_worker_bytes" (bwenDualShardAbi workLen outLen)
      (bwenDualShardWorkerPost outLen) :=
  bwenDualShardReal.lift List.mem_cons_self (bwenDualShardWorker_callSpec workLen outLen hout)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_dual_shard_reduce_bytes`. -/
public theorem bwenDualShardReduceX64_spec (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardImg.Spec byteSem (bwenDualShardDom workLen outLen)
      "bwen_dual_shard_reduce_bytes" (bwenDualShardAbi workLen outLen)
      (bwenDualShardReducePost outLen) :=
  bwenDualShardReal.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (bwenDualShardReduce_callSpec workLen outLen hout)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_dual_shard_check_single_bytes`. -/
public theorem bwenDualShardSingleX64_spec (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardImg.Spec byteSem (bwenDualShardDom workLen outLen)
      "bwen_dual_shard_check_single_bytes" (bwenDualShardAbi workLen outLen)
      (bwenDualShardSinglePost outLen) :=
  bwenDualShardReal.lift (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenDualShardSingle_callSpec workLen outLen hout)

#assert_std3 bwenDualShardReal
#assert_std3 bwenDualShardWorkerX64_spec
#assert_std3 bwenDualShardReduceX64_spec
#assert_std3 bwenDualShardSingleX64_spec

end LeanQbe.T.Examples.NumOpt.Amd64.DualShard
