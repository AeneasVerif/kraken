/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV4X64Img
public import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV4X64Img
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Cert
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Computable Bit-Exact `1,589`-Fn X64 Stage-4 Deep-DAG `RoCodeImage` (`Lk4fSfV4DeepX64Img`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, zero `sorry`, zero `unsafe`, zero
`maxHeartbeats`: reuses ALL `1,568` pre-materialized computable directives from
`Lk4fSfV4X64Img.lkSfV4MultiBinX64CodeComp` and appends ONLY the `+21` `KernelV4Deep` delta
functions (`lkSfV4DeepPreX64AllCode ++ lkSfV4DeepDrvX64AllCode`) into the bit-exact `1,589`-fn
computable directive stream `lkSfV4DeepMultiBinX64CodeComp` (`990` `KernelV4Deep` + `599`
deduplicated 6-solver fns), verifying at compile time ALL 6 conjuncts of
`lkSfV4DeepMultiBinX64Built` (`assembleX64RoCodeImage`, `CodeImage.checkValid`, `nxValid`,
`relocsValid true`, `checkRoImgConformsAt`, `checkCodeOffsetsPosGen` on ALL `26` `.fnAddr` +
`9` extra code syms, and `12` `.data.rel.ro` relocations).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4DeepX64Img

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV4X64Img
open LeanQbeTest.T.Lk4fSfV4DeepX64Cert
open LeanQbeTest.T.Lk4fSfV4DeepX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4DeepX64Img"

public section

/-- Bit-exact computable `1,589`-fn x86-64 directive stream (`990` `KernelV4Deep` + `599`
6-solver). -/
@[expose] def lkSfV4DeepMultiBinX64CodeComp : List Kraken.X64.Directive :=
  lkSfV4MultiBinX64CodeComp ++ lkSfV4DeepPreX64AllCode ++ lkSfV4DeepDrvX64AllCode

end

#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  match assembleX64RoCodeImage {} lkSfV4DeepMultiBinRoExports
      lkSfV4DeepMultiBinX64CodeComp lkSfV4DeepMultiBinRoDefs with
  | Except.error e =>
      throwError "assembleX64RoCodeImage failed on 1589-fn Stage-4 deep-DAG image: {e}"
  | Except.ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfV4DeepMultiBinRoExports with
    | Except.error e => throwError "CodeImage.checkValid failed: {e}"
    | Except.ok _ => pure ()
    if !img.nxValid lkSfV4DeepMultiBinRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !img.relocsValid true then
      throwError "RoCodeImage.relocsValid true failed"
    if !checkRoImgConformsAt img lkSfV4DeepMultiBinRoDefs then
      throwError "checkRoImgConformsAt failed on lkSfV4DeepMultiBinRoDefs"
    if !checkCodeOffsetsPosGen img lkSfV4DeepAllFnAddrSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV4DeepAllFnAddrSyms"
    if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV2MultiBinExtraCodeSyms"
    if img.roRelocs.length != 12 then
      throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
    IO.println s!"Lk4fSfV4DeepX64Img OK: 1589 fns (6 solvers, 135 exports, \
      text={img.text.size}B, code={img.codeSize}B, rodataOff={img.rodataOff}B, \
      roRelocs={img.roRelocs.length}, asm={t1 - t0}ms)"

#assert_std3 lkSfV4DeepMultiBinX64CodeComp

end LeanQbeTest.T.Lk4fSfV4DeepX64Img
