/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Img
public import LeanQbeTest.T.Lk4fSfV4X64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Img
meta import LeanQbeTest.T.Lk4fSfV4X64IndPlan
meta import LeanQbeTest.T.Lk4fSfV4X64Cert
meta import LeanQbeTest.T.Lk4fSfV4X64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Computable Bit-Exact `1,568`-Fn X64 Stage-4 6-Solver `RoCodeImage` (`Lk4fSfV4X64Img`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`:
reuses ALL pre-materialized computable directive shards from `Lk4fSfV3HighFuelX64Img` and appends
ONLY the `+34` Stage-4 delta functions (`lkSfV4IndX64AllCode` + `lkSfV4OwnX64AllCode`) into the
bit-exact `1,568`-fn computable directive stream `lkSfV4MultiBinX64CodeComp` (`969` `KernelV4` +
`599` deduplicated 6-solver fns), verifying at compile time ALL 6 conjuncts of
`lkSfV4MultiBinX64Built` (`assembleX64RoCodeImage`, `CodeImage.checkValid`, `nxValid`,
`relocsValid true`, `checkRoImgConformsAt`, `checkCodeOffsetsPosGen` on ALL `22` `.fnAddr` +
`9` extra code syms, and `12` `.data.rel.ro` relocations).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4X64Img

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Img
open LeanQbeTest.T.Lk4fSfV4X64IndPlan
open LeanQbeTest.T.Lk4fSfV4X64Cert
open LeanQbeTest.T.Lk4fSfV4X64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4X64Img"

public section

/-- Bit-exact computable `1,568`-fn x86-64 directive stream (`969` `KernelV4` + `599` 6-solver). -/
@[expose] def lkSfV4MultiBinX64CodeComp : List Kraken.X64.Directive :=
  lkSfRtX64AllCode ++ lkSfV3HfDecX64CompCode ++ lkSfAccX64AllCode ++ lkSfV2TcX64AllCode ++
  lkSfV2NbHelperX64AllCode ++ lkSfV3AdPre12X64AllCode ++ lkSfV3HfIndTcWrapX64CompCode ++
  lkSfV3AdMid23X64AllCode ++ lkSfV3HfIndEntryX64CompCode ++ lkSfV3NestedX64AllCode ++
  lkSfV3HfGuardCbX64CompCode ++ lkSfV3HfCbX64AllCode ++ lkSfV3AdPost68X64AllCode ++
  lkSfV3OwnEntry10X64AllCode ++ lkSfV3HfDriverX64AllCode ++
  lkSfV4IndX64AllCode ++ lkSfV4OwnX64AllCode ++ lkSfV3HfMultiSolverCompCode

end

#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  match assembleX64RoCodeImage {} lkSfV4MultiBinRoExports
      lkSfV4MultiBinX64CodeComp lkSfV4MultiBinRoDefs with
  | Except.error e =>
      throwError "assembleX64RoCodeImage failed on 1568-fn Stage-4 image: {e}"
  | Except.ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfV4MultiBinRoExports with
    | Except.error e => throwError "CodeImage.checkValid failed: {e}"
    | Except.ok _ => pure ()
    if !img.nxValid lkSfV4MultiBinRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !img.relocsValid true then
      throwError "RoCodeImage.relocsValid true failed"
    if !checkRoImgConformsAt img lkSfV4MultiBinRoDefs then
      throwError "checkRoImgConformsAt failed on lkSfV4MultiBinRoDefs"
    if !checkCodeOffsetsPosGen img lkSfV4AllFnAddrSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV4AllFnAddrSyms"
    if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV2MultiBinExtraCodeSyms"
    if img.roRelocs.length != 12 then
      throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
    IO.println s!"Lk4fSfV4X64Img OK: 1568 fns (6 solvers, 104 exports, \
      text={img.text.size}B, code={img.codeSize}B, rodataOff={img.rodataOff}B, \
      roRelocs={img.roRelocs.length}, asm={t1 - t0}ms)"

#assert_std3 lkSfV4MultiBinX64CodeComp

end LeanQbeTest.T.Lk4fSfV4X64Img
