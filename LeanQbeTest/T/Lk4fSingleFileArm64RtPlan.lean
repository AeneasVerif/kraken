/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk4fSingleFileCommon
meta import Lean
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc` & `AccPlain`) Verified `DirectCertGen` Plan

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`: lowers Layer 1 SWAR
(`593` fns, `0` externs, `allowCallInd := false`, `maxBound <= 1280`), Layer 1b Mode-V (`13` fns,
`indBudget := 8192`, `maxBound <= 8704`), and Pass-1 Layer 1b Plain (`13` fns, `indBudget := 0`,
`maxBound <= 1536`, sharing the EXACT SAME `lkSfAccArm64AllCode`)!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64RtPlan

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64RtPlan"

public section

@[expose] def lkSfRtArm64Targ : Target := targetNoPostPair armTarget

@[reducible, expose] def lkSfRtArm64Isa : Isa := { armIsa with postPair? := none }

@[expose] def lkSfRtArm64Ctx : CompileCtx :=
  { CompileCtx.roInd [] [] [] 0 with caps := { allowTables := false, allowCallInd := false } }

@[expose] def lkSfRtArm64Ext0 : List (SigEntry × Nat) := []

@[expose] def lkSfAccArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 8192

@[expose] def lkSfAccArm64PlainCtx : CompileCtx :=
  CompileCtx.roInd [] [] [] 0

@[expose] def lkSfAccArm64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBounds armLegalTarget lkSfAccHookExterns 1280)

run_cmd do
  let nilExt := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern)
  emitDirectPlan "lkSfRtArm64" ``lkSfRtArm64Isa ``lkSfRtArm64Ctx ``lkSfRtArm64Ext0
    nilExt lkSfRtArm64Isa lkSfRtArm64Ctx 0 lkSfRtArm64Ext0 lkSfRtLiveSwar_fns 1280 28
  emitDirectPlan "lkSfAccArm64" ``lkSfRtArm64Isa ``lkSfAccArm64Ctx ``lkSfAccArm64Ext0
    (Lean.mkConst ``lkSfAccHookExterns) lkSfRtArm64Isa lkSfAccArm64Ctx 0
    lkSfAccArm64Ext0 lkSfAccHook_fns 8704 13
  emitDirectSubPlan "lkSfAccArm64" "lkSfAccArm64Plain" ``lkSfRtArm64Isa ``lkSfAccArm64Ext0
    (Lean.mkConst ``lkSfAccHookExterns) lkSfRtArm64Isa lkSfAccArm64PlainCtx 0
    lkSfAccArm64Ext0 lkSfAccHook_fns (List.range lkSfAccHook_fns.length) 1536

end

end LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
