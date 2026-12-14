/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.FullKernel
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 `Rt` Verified `DirectCertGen` Plan (`Lk3cFullKernelArm64RtPlan`)

Strictly Arm64-isolated (`checkEnvNoX64`, `<= std3`, `0` `maxHeartbeats`): lowers all `439`
acyclic functions of `lkFkRtLiveSwar_fns` in parallel and materializes per-function `TFlatFn`s,
literal O(1) cons-linked `ext_k`, hints, code, and bounds for balanced round-robin shards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64RtPlan"

public section

@[expose] def lkFkRtArm64Targ : Target := targetNoPostPair armTarget

@[reducible, expose] def lkFkRtArm64Isa : Isa := { armIsa with postPair? := none }

@[expose] def lkFkRtArm64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 0

@[expose] def lkFkRtArm64Ext0 : List (SigEntry × Nat) := []

theorem compileModuleGenDirectAux_cons {ctx : CompileCtx} {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext : List (SigEntry × Nat)}
    {f : Fn} {fs : List Fn} {h : I.Hints} {hs : List I.Hints}
    {c₁ c₂ : List I.Directive} {b₁ : Nat} {b₂ : List (Sym × Nat)}
    (h1 : compileModuleGenDirectAux ctx I raBytes ext exits nX [f] [h] =
      .ok (c₁, [(f.name, b₁)]))
    (h2 : compileModuleGenDirectAux ctx I raBytes ((f.sig, b₁) :: ext) exits nX fs hs =
      .ok (c₂, b₂)) :
    compileModuleGenDirectAux ctx I raBytes ext exits nX (f :: fs) (h :: hs) =
      .ok (c₁ ++ c₂, (f.name, b₁) :: b₂) :=
  compileModuleGenDirectAux_append h1 h2

run_cmd do
  let fns := lkFkRtLiveSwar_fns
  if fns.length != 439 then
    throwError "expected 439 fns, got {fns.length}"
  let tfs : List TFlatFn := fns.map fun f => ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
  let hintTasks := fns.map fun f => Task.spawn fun () => Spill.hints lkFkRtArm64Isa f []
  let hintsList := hintTasks.map Task.get
  let mut extAcc := lkFkRtArm64Ext0
  let mut compiledRev :
      List (SigEntry × lkFkRtArm64Isa.Hints × List lkFkRtArm64Isa.Directive × Nat) := []
  for (f, h) in fns.zip hintsList do
    match compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 extAcc [] 0 [f] [h] with
    | .ok (c, [(_, b)]) =>
      if b > 4096 then
        throwError "{f.name}: bound {b} > 4096"
      compiledRev := (f.sig, h, c, b) :: compiledRev
      extAcc := (f.sig, b) :: extAcc
    | .ok _ => throwError "{f.name}: unexpected bounds shape"
    | .error e => throwError "{f.name}: {e}"
  let compiledList := compiledRev.reverse
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let isaE := Lean.mkConst ``lkFkRtArm64Isa
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let listHintsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) hintsTy
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  Lean.Elab.Command.liftCoreM do
    let (_fl, fn) ← InlineMeta.emitMatFnDefs (ns ++ `lkFkRtArm64Mat) tfs false
    let fnArr := fn.toArray
    addCertDef (ns ++ `lkFkRtArm64_ext0) tys.listExtTy (Lean.mkConst ``lkFkRtArm64Ext0) false
    let mut hConsts : Array Lean.Expr := #[]
    let mut cConsts : Array Lean.Expr := #[]
    let mut bConsts : Array Lean.Expr := #[]
    for ((fsig, h, c, b), idx) in compiledList.zipIdx do
      let hNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_h{idx}"
      let cNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_c{idx}"
      let bNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_b{idx}"
      let extNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_ext{idx}"
      let extNextNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_ext{idx + 1}"
      addCertDef hNm hintsTy (Lean.toExpr h) false
      addCertDef cNm listDirTy (Lean.toExpr c) false
      addCertDef bNm tys.natTy (Lean.mkNatLit b) false
      let pairE := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.sigTy tys.natTy (Lean.toExpr fsig) (Lean.mkConst bNm)
      let nextExt := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero])
        extPairTy pairE (Lean.mkConst extNm)
      addCertDef extNextNm tys.listExtTy nextExt false
      hConsts := hConsts.push (Lean.mkConst hNm)
      cConsts := cConsts.push (Lean.mkConst cNm)
      bConsts := bConsts.push (Lean.mkConst bNm)
    let groups : List (Nat × Nat) :=
      [ (0, 28)
      , (28, 56)
      , (56, 84)
      , (84, 112)
      , (112, 140)
      , (140, 168)
      , (168, 196)
      , (196, 224)
      , (224, 252)
      , (252, 280)
      , (280, 308)
      , (308, 336)
      , (336, 364)
      , (364, 392)
      , (392, 420)
      , (420, 439) ]
    let mut gFnsConsts : List Lean.Expr := []
    let mut gHintsConsts : List Lean.Expr := []
    let mut gCodeConsts : List Lean.Expr := []
    let mut gBndsConsts : List Lean.Expr := []
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut sf := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut sh := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut sc := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut sb := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fC := fnArr[idx]!
        let fNameLit := Lean.toExpr (fns[idx]?.map Fn.name |>.getD "")
        sf := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC sf
        sh := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hConsts[idx]! sh
        sc := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cConsts[idx]! sc
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameLit bConsts[idx]!
        sb := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair sb
      let gfNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_fns"
      let ghNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_hints"
      let gcNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_code"
      let gbNm := ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_bnds"
      addCertDef gfNm tys.listFnTy sf false
      addCertDef ghNm listHintsTy sh false
      addCertDef gcNm listDirTy sc false
      addCertDef gbNm tys.listBoundsTy sb false
      gFnsConsts := gFnsConsts ++ [Lean.mkConst gfNm]
      gHintsConsts := gHintsConsts ++ [Lean.mkConst ghNm]
      gCodeConsts := gCodeConsts ++ [Lean.mkConst gcNm]
      gBndsConsts := gBndsConsts ++ [Lean.mkConst gbNm]
    let foldApp (u : Lean.Level) (ty : Lean.Expr) (cs : List Lean.Expr) : Lean.Expr :=
      match cs.reverse with
      | [] => Lean.mkApp (Lean.mkConst ``List.nil [u]) ty
      | last :: revRest =>
        revRest.foldl (fun acc x => Lean.mkApp3 (Lean.mkConst ``List.append [u]) ty x acc) last
    let allFnsE := foldApp .one tys.fnTy gFnsConsts
    let allHintsE := foldApp .zero hintsTy gHintsConsts
    let allCodeE := foldApp .zero dirTy gCodeConsts
    let allBndsE := foldApp .zero bndPairTy gBndsConsts
    let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
    let roNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef)
    let extsE := (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
    let modVal := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) allFnsE extsE exitsNil roNil
    addCertDef (ns ++ `lkFkRtArm64MatMod) (Lean.mkConst ``LeanQbe.T.Module) modVal false
    addCertDef (ns ++ `lkFkRtArm64AllHints) listHintsTy allHintsE false
    addCertDef (ns ++ `lkFkRtArm64AllCode) listDirTy allCodeE false
    addCertDef (ns ++ `lkFkRtArm64AllBnds) tys.listBoundsTy allBndsE false

end

end LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
