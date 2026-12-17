/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Layer 1 (`Rt`) + Layer 1b (`Acc`) Verified `DirectCertGen` Plan

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: lowers Layer 1
(`506` fns, `0` externs, `0` `callInd`, `maxBound ≤ 4096`) and Layer 1b (`13` fns,
`indBudget := 2048` for host `accel_cb` with runtime `ScopedAccelGuard`, `maxBound ≤ 8192`),
emitting computable chunked `AllCode` streams (`compile := true`) for direct ELF64 emission.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64RtPlan

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64RtPlan"

public section

@[expose] def lkFkRtX64Targ : Target := targetNoPostPair x64Target

@[reducible, expose] def lkFkRtX64Isa : Isa := { x64Isa with postPair? := none }

@[expose] def lkFkRtX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 0

@[expose] def lkFkRtX64Ext0 : List (SigEntry × Nat) := []

@[expose] def lkFkAccX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 2048

@[expose] def lkFkAccX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBounds x64LegalTarget lkFkAccHookExterns 4096)

run_cmd do
  let ns ← Lean.getCurrNamespace
  let plan := mkLkRtInlPlan lkFkRtLiveMod
  let inlMod := lkFkRtLiveMod.inlinePlan plan
  Lean.Elab.Command.liftCoreM do
    addCertDef (ns ++ `lkFkRtX64InlPlan) (Lean.mkConst ``LeanQbe.T.InlPlan)
      (Lean.toExpr plan) true
    addCertDef (ns ++ `lkFkRtX64InlMod) (Lean.mkConst ``LeanQbe.T.Module)
      (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``lkFkRtLiveMod) (Lean.mkConst (ns ++ `lkFkRtX64InlPlan))) false
  let nilExt := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern)
  emitDirectPlan "lkFkRtX64" ``lkFkRtX64Isa ``lkFkRtX64Ctx ``lkFkRtX64Ext0
    nilExt lkFkRtX64Isa lkFkRtX64Ctx 8 lkFkRtX64Ext0 inlMod.fns 4096 28
  emitDirectPlan "lkFkAccX64" ``lkFkRtX64Isa ``lkFkAccX64Ctx ``lkFkAccX64Ext0
    (Lean.mkConst ``lkFkAccHookExterns) lkFkRtX64Isa lkFkAccX64Ctx 8
    lkFkAccX64Ext0 lkFkAccHook_fns 8192 13

end

end LeanQbeTest.T.Lk3cFullKernelX64RtPlan
