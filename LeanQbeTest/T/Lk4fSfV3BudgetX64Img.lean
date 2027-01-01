/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV3BudgetX64Emit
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
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Materialized `1,494`-Fn V3-Budget 6-Solver X64 `RoCodeImage` (`Lk4fSfV3BudgetX64Img`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `unsafe`, `0`
`maxHeartbeats`: extracts the bit-exact computable `1,494`-fn `List x64Target.Directive` stream
from the certified segments of `Lk4fSfV3BudgetX64Emit` via `ImageCheckElabCore.exprListOf`
(`0` re-lowering, `0` `compileModule`) and verifies all 6 conjuncts of
`lkSfV3BudgetMultiBinX64Built` (`assembleX64RoCodeImage`, `CodeImage.checkValid`, `nxValid`,
`relocsValid true`, `checkRoImgConformsAt`, `checkCodeOffsetsPosGen`, `12` `.data.rel.ro` relocs)
on the concrete assembled `RoCodeImage`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3BudgetX64Img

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
open LeanQbeTest.T.Lk4fSfV3BudgetX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3BudgetX64Img"

private noncomputable def v3DecFlatCode : Kraken.X64.Program := lkSfV3DecX64Cert.code
private noncomputable def v3IndTcWrapFlatCode : Kraken.X64.Program := lkSfV3IndTcWrapX64Cert.code
private noncomputable def v3IndEntryFlatCode : Kraken.X64.Program := lkSfV3IndEntryX64Cert.code
private noncomputable def v3GuardCbFlatCode : Kraken.X64.Program := lkSfV3GuardCbX64Cert.code
private noncomputable def v3CecFdFlatCode : Kraken.X64.Program := FrontDoor.cecFdLC.code
private noncomputable def v3CecFdWrapFlatCode : Kraken.X64.Program := mbCecFdWrapCert.code
private noncomputable def v3AriscaDedupChunks :
    List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  ariscaX64Cert.chunks.take 3 ++ ariscaX64Cert.chunks.drop 4
private noncomputable def v3ArD0 : Kraken.X64.Program := chunksCode (v3AriscaDedupChunks.take 8)
private noncomputable def v3ArD1 : Kraken.X64.Program :=
  chunksCode ((v3AriscaDedupChunks.drop 8).take 8)
private noncomputable def v3ArD2 : Kraken.X64.Program :=
  chunksCode ((v3AriscaDedupChunks.drop 16).take 8)
private noncomputable def v3ArD3 : Kraken.X64.Program :=
  chunksCode ((v3AriscaDedupChunks.drop 24).take 8)
private noncomputable def v3ArD4 : Kraken.X64.Program :=
  chunksCode ((v3AriscaDedupChunks.drop 32).take 8)
private noncomputable def v3ArD5 : Kraken.X64.Program := chunksCode (v3AriscaDedupChunks.drop 40)
private noncomputable def v3LratFlatCode : Kraken.X64.Program := lratCert.code
private noncomputable def v3OrderFlatCode : Kraken.X64.Program := NativeGrindLinarith.orderCert.code

private meta def mkOneShardExprV3 (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let ds ← LeanQbe.T.AsmV2.ImageCheckElabCore.exprListOf "v3b" "shard" (Lean.mkConst nm)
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
      let val ← Lean.Elab.Command.liftTermElabM (mkOneShardExprV3 srcNms[idx]!)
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
  mkComp "lkSfV3DecX64CompCode" #[``v3DecFlatCode]
  mkComp "lkSfV3IndTcWrapX64CompCode" #[``v3IndTcWrapFlatCode]
  mkComp "lkSfV3IndEntryX64CompCode" #[``v3IndEntryFlatCode]
  mkComp "lkSfV3GuardCbX64CompCode" #[``v3GuardCbFlatCode]
  mkComp "lkSfV3MultiSolverCompCode"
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
     , ``v3CecFdFlatCode, ``v3CecFdWrapFlatCode
     , ``v3ArD0, ``v3ArD1, ``v3ArD2, ``v3ArD3, ``v3ArD4, ``v3ArD5
     , ``v3LratFlatCode, ``v3OrderFlatCode ]

  let segs : Array Lean.Expr :=
    #[ Lean.mkConst ``lkSfRtX64AllCode
     , Lean.mkConst (ns ++ `lkSfV3DecX64CompCode)
     , Lean.mkConst ``lkSfAccX64AllCode
     , Lean.mkConst ``lkSfV2TcX64AllCode
     , Lean.mkConst ``lkSfV2NbHelperX64AllCode
     , Lean.mkConst ``lkSfV3AdPre12X64AllCode
     , Lean.mkConst (ns ++ `lkSfV3IndTcWrapX64CompCode)
     , Lean.mkConst ``lkSfV3AdMid23X64AllCode
     , Lean.mkConst (ns ++ `lkSfV3IndEntryX64CompCode)
     , Lean.mkConst (ns ++ `lkSfV3GuardCbX64CompCode)
     , Lean.mkConst ``lkSfV3AdPost68X64AllCode
     , Lean.mkConst ``lkSfV3EntryX64AllCode
     , Lean.mkConst (ns ++ `lkSfV3MultiSolverCompCode) ]
  let mut fullCode := segs[segs.size - 1]!
  for revI in [1 : segs.size] do
    fullCode := Lean.mkApp2 appC segs[segs.size - 1 - revI]! fullCode
  Lean.Elab.Command.liftCoreM do
    let d := Lean.Declaration.defnDecl {
      name := ns ++ `lkSfV3BudgetMultiBinX64CodeComp, levelParams := [], type := listDirTy,
      value := fullCode, hints := .abbrev, safety := .safe }
    Lean.addAndCompile d

end

#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  match assembleX64RoCodeImage {} lkSfV3BudgetMultiBinRoExports
      lkSfV3BudgetMultiBinX64CodeComp lkSfV3BudgetMultiBinRoDefs with
  | Except.error e =>
      throwError "assembleX64RoCodeImage failed on 1494-fn V3-budget image: {e}"
  | Except.ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfV3BudgetMultiBinRoExports with
    | Except.error e => throwError "CodeImage.checkValid failed: {e}"
    | Except.ok _ => pure ()
    if !img.nxValid lkSfV3BudgetMultiBinRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !img.relocsValid true then
      throwError "RoCodeImage.relocsValid true failed"
    if !checkRoImgConformsAt img lkSfV3BudgetMultiBinRoDefs then
      throwError "checkRoImgConformsAt failed on lkSfV3BudgetMultiBinRoDefs"
    if !checkCodeOffsetsPosGen img lkSfV3BudgetAllFnAddrSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV3BudgetAllFnAddrSyms"
    if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV2MultiBinExtraCodeSyms"
    if img.roRelocs.length != 12 then
      throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
    IO.println s!"Lk4fSfV3BudgetX64Img OK: 1494 fns (6 solvers, 71 exports, \
      text={img.text.size}B, code={img.codeSize}B, rodataOff={img.rodataOff}B, \
      roRelocs={img.roRelocs.length}, asm={t1 - t0}ms)"

#assert_std3 lkSfV3DecX64CompCode
#assert_std3 lkSfV3IndTcWrapX64CompCode
#assert_std3 lkSfV3IndEntryX64CompCode
#assert_std3 lkSfV3GuardCbX64CompCode
#assert_std3 lkSfV3MultiSolverCompCode
#assert_std3 lkSfV3BudgetMultiBinX64CodeComp

end LeanQbeTest.T.Lk4fSfV3BudgetX64Img
