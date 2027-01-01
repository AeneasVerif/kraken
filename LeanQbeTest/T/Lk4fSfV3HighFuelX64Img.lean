/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit
import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
import LeanQbe.T.Examples.Cec.Build.Amd64.Core
import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Amd64.AriscaCert
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.AsmV2.ImageCheckElabCore
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Examples.Cec.Build.Amd64.Core
meta import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Amd64.AriscaCert
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Computable Bit-Exact `1,534`-Fn X64 V3-HighFuel 6-Solver `RoCodeImage` (`Lk4fSfV3HighFuelX64Img`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`:
materializes the **EXACT** computable directive stream `lkSfV3HighFuelMultiBinX64CodeComp`
corresponding 1:1 to `lkSfV3HighFuelMultiBinAllX64Code` (`1,534` fns: `935` `KernelV3HighFuel` +
`599` deduplicated 6-solver fns) and verifies at compile time all 6 conjuncts of
`lkSfV3HighFuelMultiBinX64Built` (`assembleX64RoCodeImage`, `CodeImage.checkValid`, `nxValid`,
`checkRoImgConformsAt`, `checkCodeOffsetsPosGen` on ALL `21` `.fnAddr` + `9` extra code syms, and
`12` `.data.rel.ro` relocations).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64Img

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples LeanQbe.T.Amd64.AriscaCert LeanQbe.T.Amd64.LratBytes
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64Img"

private noncomputable def v3hfDecFlatCode : Kraken.X64.Program := lkSfV3DecX64Cert.code
private noncomputable def v3hfIndTcWrapFlatCode : Kraken.X64.Program := lkSfV3IndTcWrapX64Cert.code
private noncomputable def v3hfIndEntryFlatCode : Kraken.X64.Program := lkSfV3IndEntryX64Cert.code
private noncomputable def v3hfGuardCbFlatCode : Kraken.X64.Program := lkSfV3GuardCbX64Cert.code
private noncomputable def v3hfCecFdFlatCode : Kraken.X64.Program := FrontDoor.cecFdLC.code
private noncomputable def v3hfCecFdWrapFlatCode : Kraken.X64.Program := mbCecFdWrapCert.code
private noncomputable def v3hfAriscaDedupChunks :
    List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  ariscaX64Cert.chunks.take 3 ++ ariscaX64Cert.chunks.drop 4
private noncomputable def v3hfArD0 : Kraken.X64.Program := chunksCode (v3hfAriscaDedupChunks.take 8)
private noncomputable def v3hfArD1 : Kraken.X64.Program :=
  chunksCode ((v3hfAriscaDedupChunks.drop 8).take 8)
private noncomputable def v3hfArD2 : Kraken.X64.Program :=
  chunksCode ((v3hfAriscaDedupChunks.drop 16).take 8)
private noncomputable def v3hfArD3 : Kraken.X64.Program :=
  chunksCode ((v3hfAriscaDedupChunks.drop 24).take 8)
private noncomputable def v3hfArD4 : Kraken.X64.Program :=
  chunksCode ((v3hfAriscaDedupChunks.drop 32).take 8)
private noncomputable def v3hfArD5 : Kraken.X64.Program :=
  chunksCode (v3hfAriscaDedupChunks.drop 40)
private noncomputable def v3hfLratFlatCode : Kraken.X64.Program := lratCert.code
private noncomputable def v3hfOrderFlatCode : Kraken.X64.Program :=
  NativeGrindLinarith.orderCert.code

private meta def mkOneShardExprV3Hf (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let ds ← LeanQbe.T.AsmV2.ImageCheckElabCore.exprListOf "v3hf" "shard" (Lean.mkConst nm)
  let mut parts : Array Lean.Expr := #[]
  let mut i := 0
  while i < ds.size do
    let hi := min ds.size (i + 16)
    let mut seg := nilE
    for j in [0 : hi - i] do
      seg := Lean.mkApp2 consC ds[hi - 1 - j]! seg
    parts := parts.push seg
    i := hi
  let rec merge (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (merge fuel' lo mid) (merge fuel' mid hi)
      else parts[lo]!
  return merge (parts.size + 1) 0 parts.size

public section

run_cmd do
  let ns ← Lean.getCurrNamespace
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let mkComp (shortNm : String) (srcNms : Array Lean.Name) :
      Lean.Elab.Command.CommandElabM Unit := do
    let mut sConsts : Array Lean.Expr := #[]
    for idx in [:srcNms.size] do
      let val ← Lean.Elab.Command.liftTermElabM (mkOneShardExprV3Hf srcNms[idx]!)
      let declNm ← Lean.Elab.Command.liftCoreM do
        let pnm := Lean.mkPrivateName (← Lean.getEnv)
          (ns ++ Lean.Name.mkSimple s!"{shortNm}_s{idx}")
        let d := Lean.Declaration.defnDecl {
          name := pnm, levelParams := [], type := listDirTy, value := val,
          hints := .abbrev, safety := .safe }
        Lean.addAndCompile d
        pure pnm
      sConsts := sConsts.push (Lean.mkConst declNm)
    let rec mergeC (fuel lo hi : Nat) : Lean.Expr :=
      match fuel with
      | 0 => nilE
      | fuel' + 1 =>
        if hi ≤ lo then nilE
        else if lo + 1 < hi then
          let mid := (lo + hi) / 2
          Lean.mkApp2 appC (mergeC fuel' lo mid) (mergeC fuel' mid hi)
        else sConsts[lo]!
    let allVal := mergeC (sConsts.size + 1) 0 sConsts.size
    Lean.Elab.Command.liftCoreM do
      let d := Lean.Declaration.defnDecl {
        name := ns ++ Lean.Name.mkSimple shortNm, levelParams := [], type := listDirTy,
        value := allVal, hints := .abbrev, safety := .safe }
      Lean.addAndCompile d
  mkComp "lkSfV3HfDecX64CompCode" #[``v3hfDecFlatCode]
  mkComp "lkSfV3HfIndTcWrapX64CompCode" #[``v3hfIndTcWrapFlatCode]
  mkComp "lkSfV3HfIndEntryX64CompCode" #[``v3hfIndEntryFlatCode]
  mkComp "lkSfV3HfGuardCbX64CompCode" #[``v3hfGuardCbFlatCode]
  mkComp "lkSfV3HfMultiSolverCompCode"
    #[ ``NativeCec.ds0, ``NativeCec.ds1, ``NativeCec.ds2, ``NativeCec.ds3, ``NativeCec.ds4
     , ``NativeCec.ds5, ``NativeCec.ds6, ``NativeCec.ds7, ``NativeCec.ds8, ``NativeCec.ds9
     , ``NativeCec.ds10, ``NativeCec.ds11, ``NativeCec.ds12, ``NativeCec.ds13, ``NativeCec.ds14
     , ``NativeCec.ds15, ``NativeCec.ds16, ``NativeCec.ds17, ``NativeCec.ds18, ``NativeCec.ds19
     , ``NativeCec.ds20, ``NativeCec.ds21, ``NativeCec.ds22, ``NativeCec.ds23, ``NativeCec.ds24
     , ``NativeCec.ds25, ``NativeCec.ds26, ``NativeCec.ds27, ``NativeCec.ds28, ``NativeCec.ds29
     , ``NativeCec.ds30, ``NativeCec.ds31, ``NativeCec.ds32, ``NativeCec.ds33, ``NativeCec.ds34
     , ``NativeCec.ds35, ``NativeCec.ds36, ``NativeCec.ds37, ``NativeCec.ds38, ``NativeCec.ds39
     , ``NativeCec.ds40, ``NativeCec.ds41, ``NativeCec.ds42, ``NativeCec.ds43, ``NativeCec.ds44
     , ``NativeCec.ds45, ``NativeCec.ds46, ``NativeCec.ds47, ``NativeCec.ds48, ``NativeCec.ds49
     , ``NativeCec.ds50, ``NativeCec.ds51
     , ``NativeBvSolve.ds52, ``NativeBvSolve.ds53
     , ``NativeCec.ds52, ``NativeCec.ds53
     , ``v3hfCecFdFlatCode, ``v3hfCecFdWrapFlatCode
     , ``v3hfArD0, ``v3hfArD1, ``v3hfArD2, ``v3hfArD3, ``v3hfArD4, ``v3hfArD5
     , ``v3hfLratFlatCode, ``v3hfOrderFlatCode ]

  let segs : Array Lean.Expr :=
    #[ Lean.mkConst ``lkSfRtX64AllCode
     , Lean.mkConst (ns ++ `lkSfV3HfDecX64CompCode)
     , Lean.mkConst ``lkSfAccX64AllCode
     , Lean.mkConst ``lkSfV2TcX64AllCode
     , Lean.mkConst ``lkSfV2NbHelperX64AllCode
     , Lean.mkConst ``lkSfV3AdPre12X64AllCode
     , Lean.mkConst (ns ++ `lkSfV3HfIndTcWrapX64CompCode)
     , Lean.mkConst ``lkSfV3AdMid23X64AllCode
     , Lean.mkConst (ns ++ `lkSfV3HfIndEntryX64CompCode)
     , Lean.mkConst ``lkSfV3NestedX64AllCode
     , Lean.mkConst (ns ++ `lkSfV3HfGuardCbX64CompCode)
     , Lean.mkConst ``lkSfV3HfCbX64AllCode
     , Lean.mkConst ``lkSfV3AdPost68X64AllCode
     , Lean.mkConst ``lkSfV3OwnEntry10X64AllCode
     , Lean.mkConst ``lkSfV3HfDriverX64AllCode
     , Lean.mkConst (ns ++ `lkSfV3HfMultiSolverCompCode) ]
  let mut fullCode := segs[segs.size - 1]!
  for revI in [1 : segs.size] do
    fullCode := Lean.mkApp2 appC segs[segs.size - 1 - revI]! fullCode
  Lean.Elab.Command.liftCoreM do
    let d := Lean.Declaration.defnDecl {
      name := ns ++ `lkSfV3HighFuelMultiBinX64CodeComp, levelParams := [], type := listDirTy,
      value := fullCode, hints := .abbrev, safety := .safe }
    Lean.addAndCompile d

end

#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  match assembleX64RoCodeImage {} lkSfV3HighFuelMultiBinRoExports
      lkSfV3HighFuelMultiBinX64CodeComp lkSfV3HighFuelMultiBinRoDefs with
  | Except.error e =>
      throwError "assembleX64RoCodeImage failed on 1534-fn V3-high-fuel image: {e}"
  | Except.ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfV3HighFuelMultiBinRoExports with
    | Except.error e => throwError "CodeImage.checkValid failed: {e}"
    | Except.ok _ => pure ()
    if !img.nxValid lkSfV3HighFuelMultiBinRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !img.relocsValid true then
      throwError "RoCodeImage.relocsValid true failed"
    if !checkRoImgConformsAt img lkSfV3HighFuelMultiBinRoDefs then
      throwError "checkRoImgConformsAt failed on lkSfV3HighFuelMultiBinRoDefs"
    if !checkCodeOffsetsPosGen img lkSfV3HighFuelAllFnAddrSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV3HighFuelAllFnAddrSyms"
    if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV2MultiBinExtraCodeSyms"
    if img.roRelocs.length != 12 then
      throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
    IO.println s!"Lk4fSfV3HighFuelX64Img OK: 1534 fns (6 solvers, 92 exports, \
      text={img.text.size}B, code={img.codeSize}B, rodataOff={img.rodataOff}B, \
      roRelocs={img.roRelocs.length}, asm={t1 - t0}ms)"

#assert_std3 lkSfV3HfDecX64CompCode
#assert_std3 lkSfV3HfIndTcWrapX64CompCode
#assert_std3 lkSfV3HfIndEntryX64CompCode
#assert_std3 lkSfV3HfGuardCbX64CompCode
#assert_std3 lkSfV3HfMultiSolverCompCode
#assert_std3 lkSfV3HighFuelMultiBinX64CodeComp

end LeanQbeTest.T.Lk4fSfV3HighFuelX64Img
