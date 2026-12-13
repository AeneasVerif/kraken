/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img
public import LeanQbe.T.Examples.NumOpt.Proc.DualShardAvx512
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free EVEX-512 x86-64 `byteSem` Realization of `bwenDualShardAvx512Unit` (`48` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenDualShardAvx512Real : Realization byteSem bwenDualShardAvx512Unit` (`@[native_realization]`).
- `bwenDualShardAvx512WorkerX64_spec`, `bwenDualShardAvx512ReduceX64_spec`,
  `bwenDualShardAvx512SingleX64_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt

public abbrev dualShardAvx512Exports : List Sym :=
  ["bwen_dual_shard_v8_worker_bytes", "bwen_dual_shard_v8_reduce_bytes",
   "bwen_dual_shard_v8_check_single_bytes"]

public theorem bwenDualShardAvx512Img_ok :
    ImageOk bwenDualShardAvx512Img dualShardAvx512Exports :=
  ImageOk.of_checkValidNat bwenDualShardAvx512Img.valid

@[expose] public noncomputable def realizeAvx512InlinePinned (U : QbeUnit) (plan : InlPlan)
    {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      (U.mod.inlinePlan plan) [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U where
  image := img
  exports := exports
  lift hfn hspec :=
    x64Avx512_hostNativeSem_eq hostOf ▸
      (NativeMachine.realizeLinked_inlinePlan (M := x64Avx512Machine)
        (hLoaded := x64Avx512LoadedOk XedKrakenDecodeRel)
        U plan cert hmax img exports himg hostOf hhost).lift hfn hspec

/-- Closed host-free EVEX-512 x86-64 `byteSem` realization of `bwenDualShardAvx512Unit`
(`48` fns, `abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenDualShardAvx512Real :
    Realization byteSem bwenDualShardAvx512Unit :=
  realize_byteSem
    (realizeAvx512InlinePinned bwenDualShardAvx512Unit dualShardAvx512InlPlan
      bwenDualShardAvx512Cert (by decide)
      bwenDualShardAvx512Img dualShardAvx512Exports bwenDualShardAvx512Img_ok
      bwenDualShardAvx512Img.hostOf bwenDualShardAvx512Img.loaded)
    bwenDualShardAvx512Img_ok.size_lt bwenDualShardAvx512_noBareRelLabel

/-- Closed host-free EVEX-512 `CodeImage.Spec` (`byteSem`) for
`bwen_dual_shard_v8_worker_bytes`. -/
public theorem bwenDualShardAvx512WorkerX64_spec (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardAvx512Img.Spec byteSem (bwenDualShardAvx512Dom workLen outLen)
      "bwen_dual_shard_v8_worker_bytes" (bwenDualShardAvx512Abi workLen outLen)
      (bwenDualShardAvx512WorkerPost outLen) :=
  bwenDualShardAvx512Real.lift List.mem_cons_self
    (bwenDualShardAvx512Worker_callSpec workLen outLen hout)

/-- Closed host-free EVEX-512 `CodeImage.Spec` (`byteSem`) for
`bwen_dual_shard_v8_reduce_bytes`. -/
public theorem bwenDualShardAvx512ReduceX64_spec (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardAvx512Img.Spec byteSem (bwenDualShardAvx512Dom workLen outLen)
      "bwen_dual_shard_v8_reduce_bytes" (bwenDualShardAvx512Abi workLen outLen)
      (bwenDualShardAvx512ReducePost outLen) :=
  bwenDualShardAvx512Real.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (bwenDualShardAvx512Reduce_callSpec workLen outLen hout)

/-- Closed host-free EVEX-512 `CodeImage.Spec` (`byteSem`) for
`bwen_dual_shard_v8_check_single_bytes`. -/
public theorem bwenDualShardAvx512SingleX64_spec (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardAvx512Img.Spec byteSem (bwenDualShardAvx512Dom workLen outLen)
      "bwen_dual_shard_v8_check_single_bytes" (bwenDualShardAvx512Abi workLen outLen)
      (bwenDualShardAvx512SinglePost outLen) :=
  bwenDualShardAvx512Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenDualShardAvx512Single_callSpec workLen outLen hout)

#assert_std3 bwenDualShardAvx512Real
#assert_std3 bwenDualShardAvx512WorkerX64_spec
#assert_std3 bwenDualShardAvx512ReduceX64_spec
#assert_std3 bwenDualShardAvx512SingleX64_spec

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
