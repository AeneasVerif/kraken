/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 1 (`Rt`) + Layer 1b (`Acc`) Verified `DirectCertGen` Plan

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: lowers Layer 1
(`507` fns, `0` externs, `0` `callInd`, `maxBound ≤ 4096`) and Layer 1b (`13` fns,
`indBudget := 2048` for host `accel_cb` with runtime `ScopedAccelGuard`, `maxBound ≤ 8192`),
emitting computable chunked `AllCode` streams (`compile := true`) for direct ELF64 emission.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64RtPlan"

public section

@[expose] def lkFkRtArm64Targ : Target := targetNoPostPair armTarget

@[reducible, expose] def lkFkRtArm64Isa : Isa := { armIsa with postPair? := none }

@[expose] def lkFkRtArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 0

@[expose] def lkFkRtArm64Ext0 : List (SigEntry × Nat) := []

@[expose] def lkFkAccArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 2048

@[expose] def lkFkAccArm64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkExtBounds armLegalTarget lkFkAccHookExterns 4096)

run_cmd do
  let ns ← Lean.getCurrNamespace
  let plan := mkLkRtInlPlan lkFkRtLiveSwarMod
  let inlMod := lkFkRtLiveSwarMod.inlinePlan plan
  Lean.Elab.Command.liftCoreM do
    addCertDef (ns ++ `lkFkRtArm64InlPlan) (Lean.mkConst ``LeanQbe.T.InlPlan)
      (Lean.toExpr plan) true
    addCertDef (ns ++ `lkFkRtArm64InlMod) (Lean.mkConst ``LeanQbe.T.Module)
      (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``lkFkRtLiveSwarMod) (Lean.mkConst (ns ++ `lkFkRtArm64InlPlan))) false
  let nilExt := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern)
  emitDirectPlan "lkFkRtArm64" ``lkFkRtArm64Isa ``lkFkRtArm64Ctx ``lkFkRtArm64Ext0
    nilExt lkFkRtArm64Isa lkFkRtArm64Ctx 0 lkFkRtArm64Ext0 inlMod.fns 4096 28
  emitDirectPlan "lkFkAccArm64" ``lkFkRtArm64Isa ``lkFkAccArm64Ctx ``lkFkAccArm64Ext0
    (Lean.mkConst ``lkFkAccHookExterns) lkFkRtArm64Isa lkFkAccArm64Ctx 0
    lkFkAccArm64Ext0 lkFkAccHook_fns 8192 13

end

end LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
