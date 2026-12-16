/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc` & `AccPlain`) Verified `DirectCertGen` Plan

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: lowers SingleFile Layer 1
(`592` fns, `0` externs, `0` `callInd`, `0` `UpstreamEnv`, `maxBound ≤ 1280`), Layer 1b Mode-V
(`13` fns, `indBudget := 8192`, `maxBound ≤ 8704`), and Pass-1 Layer 1b Plain (`13` fns,
`indBudget := 0`, `maxBound ≤ 1536`, sharing the EXACT SAME `lkSfAccX64AllCode`)!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64RtPlan

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64RtPlan"

public section

@[expose] def lkSfRtX64Targ : Target := targetNoPostPair x64Target

@[reducible, expose] def lkSfRtX64Isa : Isa := { x64Isa with postPair? := none }

@[expose] def lkSfRtX64Ctx : CompileCtx :=
  { CompileCtx.roInd [] [] [] 0 with caps := { allowTables := false, allowCallInd := false } }

@[expose] def lkSfRtX64Ext0 : List (SigEntry × Nat) := []

@[expose] def lkSfAccX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 8192

@[expose] def lkSfAccX64PlainCtx : CompileCtx :=
  CompileCtx.roInd [] [] [] 0

@[expose] def lkSfAccX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBounds x64LegalTarget lkSfAccHookExterns 1280)

run_cmd do
  let nilExt := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern)
  emitDirectPlan "lkSfRtX64" ``lkSfRtX64Isa ``lkSfRtX64Ctx ``lkSfRtX64Ext0
    nilExt lkSfRtX64Isa lkSfRtX64Ctx 8 lkSfRtX64Ext0 lkSfRtLive_fns 1280 28
  emitDirectPlan "lkSfAccX64" ``lkSfRtX64Isa ``lkSfAccX64Ctx ``lkSfAccX64Ext0
    (Lean.mkConst ``lkSfAccHookExterns) lkSfRtX64Isa lkSfAccX64Ctx 8
    lkSfAccX64Ext0 lkSfAccHook_fns 8704 13
  emitDirectSubPlan "lkSfAccX64" "lkSfAccX64Plain" ``lkSfRtX64Isa ``lkSfAccX64Ext0
    (Lean.mkConst ``lkSfAccHookExterns) lkSfRtX64Isa lkSfAccX64PlainCtx 8
    lkSfAccX64Ext0 lkSfAccHook_fns (List.range lkSfAccHook_fns.length) 1536

end

end LeanQbeTest.T.Lk4fSingleFileX64RtPlan
