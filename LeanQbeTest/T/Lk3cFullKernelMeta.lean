/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainGen
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.MainCertInlineMeta
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Spill
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.MainCertGen
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.InlinePlanSeg
meta import LeanQbe.T.Examples.LeanKernel.FullKernel
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-!
# Arch-Free Meta Helpers for Dual-Arch Full-Kernel Verified ELF64 (`Lk3cFullKernelMeta`)

100% architecture-isolated (`0` Amd64 / `0` Arm64 / `0` `Accel/` imports) shared meta-elaborators
for both x86-64 and AArch64 full-kernel certificate plans, parallel `run_cmd` shards, and
certificate assemblers:
- `addChunkedCodeDef`: emits `<= 256`-directive computable (`compile := true`) code slices so every
  certified `cert.code` / `AllCode` stream is directly executable in `emit*FullKernelObjs` with
  ZERO re-lowering and ZERO `Spill` dependency in `Emit`.
- `emitDirectPlan`, `emitDirectShard`, `emitDirectAssemble`: shared `DirectCertGen` pipeline with
  exact `MatMod = SourceMod` proofs (`map_toFn_eq_of_reify_eq` + `castDirectCertGenModule`) and
  exact `Cert.code = AllCode` proofs.
- `emitSccPlan`, `emitSccShard`, `emitSccAssemble`: shared `LinkedCertSccTables` pipeline reading
  chunk indices programmatically from `PlanFnMeta` (immune to Tarjan SCC re-indexing).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelMeta

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Lk3cFullKernelMeta leaked forbidden imports: {bad.toList}"

public meta section

open Lean Elab Command
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-- Split a list into consecutive non-empty slices of length `<= sz`. -/
def splitChunks {α : Type} (sz : Nat) (xs : List α) : List (List α) :=
  let rec go (fuel : Nat) (rem : List α) (acc : List (List α)) : List (List α) :=
    match fuel, rem with
    | _, [] => acc.reverse
    | 0, _ => (rem :: acc).reverse
    | f + 1, _ =>
      let taken := rem.take sz
      let rest := rem.drop sz
      go f rest (taken :: acc)
  go (xs.length + 1) xs []

/-- Partition `[0, n)` into contiguous `[lo, hi)` ranges of size `<= groupSz`. -/
def makeIndexGroups (n groupSz : Nat) : List (Nat × Nat) :=
  let sz := max 1 groupSz
  let rec go (fuel lo : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      if lo >= n then acc.reverse
      else
        let hi := min n (lo + sz)
        go f hi ((lo, hi) :: acc)
  go (n + 1) 0 []

/-- Right-nested `List.append` fold over expressions of type `List ty`. -/
def foldAppendExprs (u : Lean.Level) (ty : Lean.Expr) (cs : List Lean.Expr) : Lean.Expr :=
  match cs.reverse with
  | [] => Lean.mkApp (Lean.mkConst ``List.nil [u]) ty
  | last :: revRest =>
    revRest.foldl (fun acc x => Lean.mkApp3 (Lean.mkConst ``List.append [u]) ty x acc) last

/-- Right-nested `List.append` fold terminating with `[]` (matches `List.flatMap` /
`sccChunksCodeTables` definitionally!). -/
def foldAppendNilExprs (u : Lean.Level) (ty : Lean.Expr) (cs : List Lean.Expr) : Lean.Expr :=
  cs.foldr (fun x acc => Lean.mkApp3 (Lean.mkConst ``List.append [u]) ty x acc)
    (Lean.mkApp (Lean.mkConst ``List.nil [u]) ty)

/-- Emit a computable (`compile := true`) `List Directive` definition chunked into `<= chunkSz`
slices so Lean's C compiler stays fast and bounded-RAM even on 6,000+ directive functions. -/
def addChunkedCodeDef (nm : Lean.Name) (dirTy : Lean.Expr) (dirExprs : List Lean.Expr)
    (chunkSz : Nat := 256) : CoreM Unit := do
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  if dirExprs.length ≤ chunkSz then
    addCertDef nm listDirTy (InlineMeta.mkListLit .zero dirTy dirExprs) true
  else
    let chunks := splitChunks chunkSz dirExprs
    let mut partConsts : List Lean.Expr := []
    for (ch, pi) in chunks.zipIdx do
      let pNm := nm ++ Lean.Name.mkSimple s!"p{pi}"
      addCertDef pNm listDirTy (InlineMeta.mkListLit .zero dirTy ch) true
      partConsts := partConsts ++ [Lean.mkConst pNm]
    addCertDef nm listDirTy (foldAppendExprs .zero dirTy partConsts) true

/-! ## 1. Shared `DirectCertGen` Plan, Shard, & Cert Assembler -/

/-- Lower an acyclic layer in parallel and emit materialized `TFlatFn`/`Fn` defs, O(1) cons-linked
`ext_k`, hints, computable chunked code (`compile := true`), bounds, `AllFlat`, `AllCode`,
`AllBnds`, `MatMod`, and `PlanGroups`. -/
def emitDirectPlan (pfx : String) (isaName ctxName ext0Name : Lean.Name)
    (extsExpr : Lean.Expr) (I : Isa) [Lean.ToExpr I.Hints] [Lean.ToExpr I.Directive]
    (ctx : CompileCtx) (raBytes : Nat) (ext0 : List (SigEntry × Nat))
    (fns : List Fn) (maxBound : Nat) (groupSz : Nat := 28) : CommandElabM Unit := do
  let tfs : List TFlatFn := fns.map reifyFn
  let hintTasks := fns.map fun f => Task.spawn fun () => Spill.hints I f []
  let hintsList := hintTasks.map Task.get
  let mut extAcc := ext0
  let mut compiledRev : List (SigEntry × I.Hints × List I.Directive × Nat) := []
  for (f, h) in fns.zip hintsList do
    match compileModuleGenDirectAux ctx I raBytes extAcc [] 0 [f] [h] with
    | .ok (c, [(_, b)]) =>
      if b > maxBound then
        throwError "{pfx}/{f.name}: bound {b} > {maxBound}"
      compiledRev := (f.sig, h, c, b) :: compiledRev
      extAcc := (f.sig, b) :: extAcc
    | .ok _ => throwError "{pfx}/{f.name}: unexpected bounds shape"
    | .error e => throwError "{pfx}/{f.name}: {e}"
  let compiledList := compiledRev.reverse
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
  let isaE := Lean.mkConst isaName
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let listHintsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) hintsTy
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let groups := makeIndexGroups fns.length groupSz
  liftCoreM do
    let (fl, fn) ← InlineMeta.emitMatFnDefs (ns ++ Lean.Name.mkSimple s!"{pfx}Mat") tfs false
    let flArr := fl.toArray
    let fnArr := fn.toArray
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}_ext0") tys.listExtTy
      (Lean.mkConst ext0Name) false
    let mut hConsts : Array Lean.Expr := #[]
    let mut cConsts : Array Lean.Expr := #[]
    let mut bConsts : Array Lean.Expr := #[]
    for ((fsig, h, c, b), idx) in compiledList.zipIdx do
      let hNm := ns ++ Lean.Name.mkSimple s!"{pfx}_h{idx}"
      let cNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{idx}"
      let bNm := ns ++ Lean.Name.mkSimple s!"{pfx}_b{idx}"
      let extNm := ns ++ Lean.Name.mkSimple s!"{pfx}_ext{idx}"
      let extNextNm := ns ++ Lean.Name.mkSimple s!"{pfx}_ext{idx + 1}"
      addCertDef hNm hintsTy (Lean.toExpr h) false
      addChunkedCodeDef cNm dirTy (c.map Lean.toExpr) 256
      addCertDef bNm tys.natTy (Lean.mkNatLit b) true
      let pairE := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.sigTy tys.natTy (Lean.toExpr fsig) (Lean.mkConst bNm)
      let nextExt := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero])
        extPairTy pairE (Lean.mkConst extNm)
      addCertDef extNextNm tys.listExtTy nextExt false
      hConsts := hConsts.push (Lean.mkConst hNm)
      cConsts := cConsts.push (Lean.mkConst cNm)
      bConsts := bConsts.push (Lean.mkConst bNm)
    let mut gFlatsConsts : List Lean.Expr := []
    let mut gFnsConsts : List Lean.Expr := []
    let mut gHintsConsts : List Lean.Expr := []
    let mut gCodeConsts : List Lean.Expr := []
    let mut gBndsConsts : List Lean.Expr := []
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut sfl := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) flatTy
      let mut sf := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut sh := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut sc := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut sb := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fNameLit := Lean.toExpr (fns[idx]?.map Fn.name |>.getD "")
        sfl := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) flatTy flArr[idx]! sfl
        sf := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fnArr[idx]! sf
        sh := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hConsts[idx]! sh
        sc := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cConsts[idx]! sc
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameLit bConsts[idx]!
        sb := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair sb
      let gflNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_flat"
      let gfNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_fns"
      let ghNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_hints"
      let gcNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code"
      let gbNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_bnds"
      addCertDef gflNm listFlatTy sfl false
      addCertDef gfNm tys.listFnTy sf false
      addCertDef ghNm listHintsTy sh false
      addCertDef gcNm listDirTy sc true
      addCertDef gbNm tys.listBoundsTy sb true
      gFlatsConsts := gFlatsConsts ++ [Lean.mkConst gflNm]
      gFnsConsts := gFnsConsts ++ [Lean.mkConst gfNm]
      gHintsConsts := gHintsConsts ++ [Lean.mkConst ghNm]
      gCodeConsts := gCodeConsts ++ [Lean.mkConst gcNm]
      gBndsConsts := gBndsConsts ++ [Lean.mkConst gbNm]
    let allFlatsE := foldAppendExprs .zero flatTy gFlatsConsts
    let allFnsE := foldAppendExprs .one tys.fnTy gFnsConsts
    let allHintsE := foldAppendExprs .zero hintsTy gHintsConsts
    let allCodeE := foldAppendExprs .zero dirTy gCodeConsts
    let allBndsE := foldAppendExprs .zero bndPairTy gBndsConsts
    let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
    let roNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef)
    let modVal := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) allFnsE extsExpr exitsNil roNil
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}MatMod") (Lean.mkConst ``LeanQbe.T.Module)
      modVal false
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}AllFlat") listFlatTy allFlatsE false
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}AllHints") listHintsTy allHintsE false
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode") listDirTy allCodeE true
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}AllBnds") tys.listBoundsTy allBndsE true
    let natPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.natTy tys.natTy
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}PlanGroups")
      (Lean.mkApp (Lean.mkConst ``List [.zero]) natPairTy) (Lean.toExpr groups) true
    let _ := ctxName

/-- Emit per-function kernel-verified `DirectCertGen` theorems `{pfx}_cm{idx}` for `indices` via
zero-PHOAS `compileModuleGenDirectAux_one_of_flat_eq`. -/
def emitDirectShard (planNs : Lean.Name) (pfx : String) (ctxName isaName : Lean.Name)
    (raBytes : Nat) (indices : List Nat) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let raE := Lean.mkNatLit raBytes
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let oneProdTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.natTy
  let oneResTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) oneProdTy
  let matNs := planNs ++ Lean.Name.mkSimple s!"{pfx}Mat"
  liftCoreM do
    for idx in indices do
      let fC := Lean.mkConst (matNs ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
      let flC := Lean.mkConst (matNs ++ `flat ++ Lean.Name.mkSimple s!"f{idx}")
      let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_h{idx}")
      let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{idx}")
      let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_b{idx}")
      let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{idx}")
      let fList := InlineMeta.mkListLit .one tys.fnTy [fC]
      let hList := InlineMeta.mkListLit .zero hintsTy [hE]
      let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
      let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
        tys.symTy tys.natTy fNameE bE
      let bList := InlineMeta.mkListLit .zero bndPairTy [bPair]
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[ctxE, isaE, raE, extE, exitsNil, nXE, fList, hList]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          cE bList)
      let thmTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs
      let hfRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [2]) tys.fnTy fC
      let okVal := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        oneProdTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.natTy cE bE)
      let hokRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) oneResTy okVal
      let prf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_one_of_flat_eq)
        #[ctxE, isaE, raE, extE, exitsNil, nXE, fC, flC, hfRefl, hE, cE, bE, hokRefl]
      addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}_cm{idx}") thmTy prf

/-- Assemble group proofs, full `DirectCertGen` certificate `{pfx}MatCert`, exact module equality
`{pfx}MatMod_eq : {pfx}MatMod = {sourceMod}`, source-module certificate `{pfx}Cert`, and exact
code equality `{pfx}Cert_code_eq : {pfx}Cert.code = {pfx}AllCode`. -/
def emitDirectAssemble (planNs : Lean.Name) (pfx : String) (shardOf : Nat → Lean.Name)
    (targName ctxName isaName ext0Name sourceModName wfThmName : Lean.Name)
    (raBytes maxBound : Nat) (groups : List (Nat × Nat)) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let targE := Lean.mkConst targName
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let ext0E := Lean.mkConst ext0Name
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxBound
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let matNs := planNs ++ Lean.Name.mkSimple s!"{pfx}Mat"
  let matModE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}MatMod")
  let allFlatE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllFlat")
  let allHintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllHints")
  let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
  let allBndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllBnds")
  let srcModE := Lean.mkConst sourceModName
  liftCoreM do
    let mut gEqNames : Array Lean.Name := #[]
    let mut gExtNames : Array Lean.Name := #[]
    let mut gExtsLo : Array Lean.Expr := #[]
    let mut gFns : Array Lean.Expr := #[]
    let mut gHints : Array Lean.Expr := #[]
    let mut gCodes : Array Lean.Expr := #[]
    let mut gBnds : Array Lean.Expr := #[]
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
        (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
            listDirTy tys.listBoundsTy curC curB))
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fC := Lean.mkConst (matNs ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{idx}")
        let cmE := Lean.mkConst (shardOf idx ++ Lean.Name.mkSimple s!"{pfx}_cm{idx}")
        curPrf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_cons)
          #[ctxE, isaE, raE, exitsNil, nXE, extE, fC, curFs, hE, curHs, cE, curC, bE, curB,
            cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[ctxE, isaE, raE, extLo, exitsNil, nXE, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      let gEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_eq"
      addCertThm gEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs) curPrf
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let zipped := Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
        tys.fnTy bndPairTy extPairTy zipLam gfC gbC
      let revd := Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy zipped
      let nextLhs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy revd extLo
      let gExtNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_ext_next"
      addKernelEqThm gExtNm tys.listExtTy nextLhs extHi .zero
      gEqNames := gEqNames.push gEqNm
      gExtNames := gExtNames.push gExtNm
      gExtsLo := gExtsLo.push extLo
      gFns := gFns.push gfC
      gHints := gHints.push ghC
      gCodes := gCodes.push gcC
      gBnds := gBnds.push gbC
    -- Fold group theorems into `{pfx}All_direct_eq`
    let nG := gEqNames.size
    let mut accFs := gFns[nG - 1]!
    let mut accHs := gHints[nG - 1]!
    let mut accC := gCodes[nG - 1]!
    let mut accB := gBnds[nG - 1]!
    let mut accPrf := Lean.mkConst gEqNames[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let eqG := Lean.mkConst gEqNames[gIdx]!
      let extNextG := Lean.mkConst gExtNames[gIdx]!
      let extLo := gExtsLo[gIdx]!
      let extHi := gExtsLo[gIdx + 1]!
      let gf := gFns[gIdx]!
      let gh := gHints[gIdx]!
      let gc := gCodes[gIdx]!
      let gb := gBnds[gIdx]!
      -- Rewrite `extHi` -> `zipWith ... ++ extLo` in `accPrf` using `Eq.mp (congrArg ...)`.
      let pred := Lean.Expr.lam `e tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy
          (Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
            #[ctxE, isaE, raE, Lean.Expr.bvar 0, exitsNil, nXE, accFs, accHs])
          (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
            (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
              listDirTy tys.listBoundsTy accC accB)))
        .default
      let extSym := Lean.mkApp4 (Lean.mkConst ``Eq.symm [.one]) tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
          (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
            (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
              tys.fnTy bndPairTy extPairTy
              (Lean.Expr.lam `f tys.fnTy
                (Lean.Expr.lam `p bndPairTy
                  (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
                    (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
                    (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
                      (Lean.Expr.bvar 0)))
                  .default)
                .default)
              gf gb))
          extLo)
        extHi extNextG
      let accPrfRew := Lean.mkApp6 (Lean.mkConst ``Eq.ndrec [.zero, .one])
        tys.listExtTy extHi pred accPrf
        (Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
          (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
            (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
              tys.fnTy bndPairTy extPairTy
              (Lean.Expr.lam `f tys.fnTy
                (Lean.Expr.lam `p bndPairTy
                  (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
                    (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
                    (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
                      (Lean.Expr.bvar 0)))
                  .default)
                .default)
              gf gb))
          extLo)
        extSym
      accPrf := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux_append)
        #[ctxE, isaE, raE, exitsNil, nXE, extLo, gf, accFs, gh, accHs, gc, accC, gb, accB,
          eqG, accPrfRew]
      accFs := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) tys.fnTy gf accFs
      accHs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) hintsTy gh accHs
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accC
      accB := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) bndPairTy gb accB
    let dirLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
      #[ctxE, isaE, raE, ext0E, exitsNil, nXE,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, allHintsE]
    let dirRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
      prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
        allCodeE allBndsE)
    let dirEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}All_direct_eq"
    addCertThm dirEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy dirLhs dirRhs) accPrf
    -- Prove `{pfx}All_bnds_all_true` and assemble `{pfx}MatCert : DirectCertGen ... matMod ...`
    let bleLam := Lean.Expr.lam `q bndPairTy
      (Lean.mkApp2 (Lean.mkConst ``Nat.ble)
        (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
          (Lean.Expr.bvar 0))
        maxBE)
      .default
    let allCheckE := Lean.mkApp3 (Lean.mkConst ``List.all [.zero]) bndPairTy allBndsE bleLam
    let allCheckNm := ns ++ Lean.Name.mkSimple s!"{pfx}All_bnds_all_true"
    addKernelEqThm allCheckNm (Lean.mkConst ``Bool) allCheckE (Lean.mkConst ``Bool.true) .zero
    let matCertTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE]
    let matCertVal := Lean.mkAppN (Lean.mkConst ``directCertGenOfAllBle)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE,
        allHintsE, allCodeE, allBndsE, Lean.mkConst dirEqNm, Lean.mkConst allCheckNm]
    let matCertNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatCert"
    addCertDef matCertNm matCertTy matCertVal false
    -- Prove exact `{pfx}MatMod = sourceMod` via `map_toFn_eq_of_reify_eq`!
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
    let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    let mapReifyE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
      tys.fnTy flatTy (Lean.mkConst ``reifyFn) srcFnsE
    let flatEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}AllFlat_eq"
    addKernelEqThm flatEqNm listFlatTy allFlatE mapReifyE .zero
    let mapToFnE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) allFlatE
    let matFnsFlatNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_flat_eq"
    addKernelEqThm matFnsFlatNm tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFnE .one
    let fnsEqPrf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2])
      tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFnE srcFnsE
      (Lean.mkConst matFnsFlatNm)
      (Lean.mkApp4 (Lean.mkConst ``map_toFn_eq_of_reify_eq)
        srcFnsE allFlatE (Lean.mkConst wfThmName) (Lean.mkConst flatEqNm))
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_eq"
    addCertThm fnsEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) srcFnsE)
      fnsEqPrf
    -- Build `{pfx}MatMod_eq : {pfx}MatMod = sourceMod` by `congrArg` on `Module.mk`!
    let mkLam := Lean.Expr.lam `fs tys.listFnTy
      (Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (Lean.Expr.bvar 0)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.exits) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.rodata) srcModE))
      .default
    let modEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_eq"
    let modEqPrf := Lean.mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[tys.listFnTy, modTy,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, srcFnsE,
        mkLam, Lean.mkConst fnsEqNm]
    addCertThm modEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [2]) modTy matModE srcModE) modEqPrf
    -- Cast `MatCert` to `{pfx}Cert : DirectCertGen ... sourceMod ...`
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE]
    let certVal := Lean.mkAppN (Lean.mkConst ``castDirectCertGenModule)
      #[targE, ctxE, matModE, srcModE, ext0E, exitsNil, nXE, maxBE,
        Lean.mkConst matCertNm, Lean.mkConst modEqNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{pfx}Cert"
    addCertDef certNm certTy certVal false
    -- Prove `{pfx}Cert_code_eq : {pfx}Cert.code = {pfx}AllCode` (exact link to emitted bytes!)
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen.code)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE, Lean.mkConst certNm]
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}Cert_code_eq") certCodeTy certCodePrf

/-! ## 2. Shared `LinkedCertSccTables` Shard & Cert Assembler -/

/-- Emit SCC shard theorems `{pfx}_f{fi}_cm` programmatically from `planFnMeta` (immune to Tarjan
SCC index shifts on upstream rebases!). -/
def emitSccShard (planNs : Lean.Name) (pfx : String) (isaName ltName : Lean.Name)
    (raBytes : Nat) (planFnMeta : List (Bool × Nat)) (shardId numShards : Nat) :
    CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let isaE := Lean.mkConst isaName
  let ltE := Lean.mkConst ltName
  let raE := Lean.mkNatLit raBytes
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``LeanQbe.T.CallTable
  let tablesE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resAcycTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let resRecTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String)
    listDirTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listBfnTy := Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy
  let fbfTy := Lean.mkConst `LeanQbe.T.FlatBudgetFn
  let matNs := planNs ++ Lean.Name.mkSimple s!"{pfx}Mat"
  liftCoreM do
    for ((isAcyc, ci), fi) in planFnMeta.zipIdx do
      if fi % numShards != shardId then continue
      let pfxS := s!"{pfx}_f{fi}"
      let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
      let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
      let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
      let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext")
      let thmNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_cm")
      if isAcyc then
        let flatE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_flat"))
        let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_bnds"))
        let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleTablesAux)
          #[isaE, ltE, raE, extE, exitsE, nXE, tablesE, fnsE, hintsE]
        let okVal := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
          prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
            codeE bndsE)
        let thmTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resAcycTy lhs okVal
        let hEqRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [2]) tys.listFnTy fnsE
        let hFlatRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resAcycTy okVal
        let prf := Lean.mkAppN (Lean.mkConst `LeanQbe.T.compileModuleTablesAux_of_flat_eq)
          #[isaE, ltE, raE, extE, exitsE, nXE, tablesE, fnsE, flatE, hintsE,
            codeE, bndsE, hEqRefl, hFlatRefl]
        addCertThm thmNm thmTy prf
      else
        let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs")
        let flatC := Lean.mkConst (matNs ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
        let mfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_mf"))
        let meC := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_me"))
        let fbfE := Lean.mkApp3 (Lean.mkConst `LeanQbe.T.FlatBudgetFn.mk) flatC mfC meC
        let fbfsE := InlineMeta.mkListLit .zero fbfTy [fbfE]
        let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleBudgetRecTablesAuxSupp)
          #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE, fnsE, hintsE]
        let okVal := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
          listDirTy codeE
        let thmTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resRecTy lhs okVal
        let hEqRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [2]) listBfnTy fnsE
        let hFlatRefl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resRecTy okVal
        let prf := Lean.mkAppN
          (Lean.mkConst `LeanQbe.T.compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
          #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE, fnsE, fbfsE, hintsE, codeE,
            hEqRefl, hFlatRefl]
        addCertThm thmNm thmTy prf

/-- Assemble a full `LinkedCertSccTables` certificate `{pfx}SccCert`, exact `code` equality
`{pfx}SccCert_code_eq : {pfx}SccCert.code = {pfx}AllCode`, and exact `BudgetMod` reification link
`{pfx}BudgetMod_fns_scc_eq : {pfx}BudgetMod.toModule.fns = (sccOrder lkFkTcEngine_fns).flatten`. -/
def emitSccAssemble (planNs : Lean.Name) (pfx : String) (shardOf : Nat → Lean.Name)
    (targName isaName layoutName ltName clName ext0TopName extSigsTopName expBoundsTopName :
      Lean.Name)
    (raBytes maxB : Nat) (planMeta : List (Bool × Nat)) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFnTy := tys.listFnTy
  let targE := Lean.mkConst targName
  let isaE := Lean.mkConst isaName
  let layoutE := Lean.mkConst layoutName
  let ltE := Lean.mkConst ltName
  let clE := Lean.mkConst clName
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxB
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``LeanQbe.T.CallTable
  let tablesE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let ext0TopE := Lean.mkConst ext0TopName
  let extSigsTopE := Lean.mkConst extSigsTopName
  let expBoundsTopE := Lean.mkConst expBoundsTopName
  let chunkTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables)
    #[targE, ltE, tablesE, exitsE, nXE]
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut chunkEntries : Array Lean.Expr := #[]
  let mut chunkSuppInfos :
      Array (Bool × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
        Lean.Expr × Lean.Expr × Lean.Expr)) := #[]
  for (isAcyc, nLeaves) in planMeta do
    let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext")
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs")
    if isAcyc then
      let fi := flatIdx
      flatIdx := flatIdx + 1
      let pfxS := s!"{pfx}_f{fi}"
      let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
      let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
      let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
      let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_bnds"))
      let cmE := Lean.mkConst (shardOf fi ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
      let metaNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_meta"
      let compNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_comp"
      let compE ← liftCoreM do
        let fnNamesE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
          fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) fnsE
        let metaLhs := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.checkChunkTablesBounds)
          bndsE fnNamesE maxBE
        addKernelEqThm metaNm boolTy metaLhs trueE .zero
        let compTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables)
          #[targE, ltE, tablesE, exitsE, nXE]
        let compVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileChunkTablesLit)
          #[targE, ltE, tablesE, extE, exitsE, nXE,
            fnsE, hintsE, maxBE, codeE, bndsE, cmE, Lean.mkConst metaNm]
        addCertDef compNm compTy compVal false
        pure (Lean.mkConst compNm)
      let chE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.acyc)
        #[targE, ltE, tablesE, exitsE, nXE, compE]
      chunkEntries := chunkEntries.push chE
      let info0 := (fnsE, compE, compE, compE, compE, compE, compE)
      chunkSuppInfos := chunkSuppInfos.push (true, compE, #[info0])
    else
      let subTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables)
        #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE]
      let mut subConsts : List Lean.Expr := []
      let mut leafInfos := #[]
      for li in [:nLeaves] do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let pfxS := s!"{pfx}_f{fi}"
        let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
        let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
        let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
        let cmE := Lean.mkConst (shardOf fi ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
        let subNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_l{li}_sub"
        liftCoreM do
          let auxEq :=
            Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleBudgetRecTablesAux_of_supp)
            #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
              fnsE, hintsE, codeE, cmE]
          let subVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables.mk)
            #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE, fnsE, hintsE, codeE, auxEq]
          addCertDef subNm subTy subVal false
        subConsts := subConsts ++ [Lean.mkConst subNm]
        leafInfos := leafInfos.push
          (recSigsE, extE, fnsE, hintsE, codeE, cmE, Lean.mkConst subNm)
      let scsNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_scs"
      let chkNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_chk"
      let chunkNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_chunk"
      liftCoreM do
        addCertDef scsNm (Lean.mkApp (Lean.mkConst ``List [.one]) subTy)
          (InlineMeta.mkListLit .one subTy subConsts) false
        let chkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkRecBudgetSubchunksTables)
          #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm]
        addKernelEqThm chkNm boolTy chkLhs trueE .zero
        let chVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.ofBudgetRecSubchunks)
          #[targE, ltE, tablesE, exitsE, nXE, recSigsE, extE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm, Lean.mkConst chkNm]
        addCertDef chunkNm chunkTy chVal false
      chunkEntries := chunkEntries.push (Lean.mkConst chunkNm)
      chunkSuppInfos := chunkSuppInfos.push (false, Lean.mkConst chunkNm, leafInfos)
    ci := ci + 1
  let chunksNm := ns ++ Lean.Name.mkSimple s!"{pfx}Scc_chunks"
  let linkCheckNm := ns ++ Lean.Name.mkSimple s!"{pfx}Scc_linkCheck"
  let callsCheckNm := ns ++ Lean.Name.mkSimple s!"{pfx}Scc_callsCheck"
  let bmodE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}BudgetMod")
  let modE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule) bmodE
  let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) modE
  let sccFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksFnsTables)
    #[targE, ltE, tablesE, exitsE, nXE, Lean.mkConst chunksNm]
  let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}Scc_fnsEq"
  liftCoreM do
    addCertDef chunksNm (Lean.mkApp (Lean.mkConst ``List [.one]) chunkTy)
      (InlineMeta.mkListLit .one chunkTy chunkEntries.toList) false
    let linkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkSccListTables)
      #[targE, layoutE, ltE, tablesE, exitsE, nXE, ext0TopE, Lean.mkConst chunksNm]
    addKernelEqThm linkCheckNm boolTy linkLhs trueE .zero
    let callsLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkChunksCallsTables)
      #[targE, ltE, tablesE, nXE, exitsE, extSigsTopE, Lean.mkConst chunksNm]
    addKernelEqThm callsCheckNm boolTy callsLhs trueE .zero
    addKernelEqThm fnsEqNm listFnTy modFnsE sccFnsE .one
  let mut suppProof := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_nil) ltE
  let mut maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_nil)
    #[targE, ltE, tablesE, exitsE, nXE, maxBE]
  let mut restFnsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) fnTy
  let mut restChunksE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) chunkTy
  let nCh := chunkSuppInfos.size
  for revIdx in [:nCh] do
    let i := nCh - 1 - revIdx
    let (isAcyc, objE, leafInfos) := chunkSuppInfos[i]!
    let chunkVal := chunkEntries[i]!
    if isAcyc then
      let fnsE := leafInfos[0]!.1
      let acycSupp :=
        Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables.supportsSourceTables)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE fnsE restFnsE acycSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy fnsE restFnsE
    else
      let mut curItemsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) bfnTy
      let mut curSupp := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_nil) ltE
      let nL := leafInfos.size
      for sRev in [:nL] do
        let (recSigsE, extE, leafBfsE, leafHintsE, leafCodeE, leafCmE, _) :=
          leafInfos[nL - 1 - sRev]!
        let leafSupp := Lean.mkAppN
          (Lean.mkConst ``LeanQbe.T.supportsTablesAll_of_compileModuleBudgetRecTablesAuxSupp)
          #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
            leafBfsE, leafHintsE, leafCodeE, leafCmE]
        curSupp := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_append)
          ltE leafBfsE curItemsE leafSupp curSupp
        curItemsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) bfnTy leafBfsE curItemsE
      let scsSupp := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_leaf)
        ltE curItemsE curSupp
      let chunkFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.fns)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE chunkFnsE restFnsE scsSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy chunkFnsE restFnsE
    maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_cons)
      #[targE, ltE, tablesE, exitsE, nXE, maxBE, chunkVal, restChunksE,
        Lean.mkApp (Lean.mkConst ``Nat.le_refl) maxBE, maxBProof]
    restChunksE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) chunkTy chunkVal restChunksE
  let (suppAllTy, suppAllVal, maxBLeProp) ← liftTermElabM do
    let sVal ← Lean.Meta.mkAppM ``LeanQbe.T.supportsTablesAll_of_eq
      #[Lean.mkConst fnsEqNm, suppProof]
    let lhs ← Lean.Meta.mkAppM ``LeanQbe.T.sccChunksMaxBoundTables #[Lean.mkConst chunksNm]
    pure (← Lean.instantiateMVars (← Lean.Meta.inferType sVal),
      ← Lean.instantiateMVars sVal,
      ← Lean.instantiateMVars (← Lean.Meta.mkAppM ``LE.le #[lhs, maxBE]))
  liftCoreM do
    let suppAllNm := ns ++ Lean.Name.mkSimple s!"{pfx}Scc_suppAll"
    let maxBLeNm := ns ++ Lean.Name.mkSimple s!"{pfx}Scc_maxBLe"
    addCertThm suppAllNm suppAllTy suppAllVal
    addCertThm maxBLeNm maxBLeProp maxBProof
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE]
    let certVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.ofNil)
      #[targE, layoutE, ltE, clE, modE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst callsCheckNm,
        Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{pfx}SccCert"
    addCertDef certNm certTy certVal false
    -- Exact link between `SccCert.code` and computable `{pfx}AllCode`!
    let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
    let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.code)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst certNm]
    let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}SccCert_code_eq") certCodeTy certCodePrf

/-- Curated zero-soundness-compromise hot-leaf & allocator/RC `InlPlan` for Layer 1 (`Rt`),
eliminating out-of-line calls to 1-15 node getters (`lk_ctor_get`, `lk_expr_data`, `lk_obj_tag`,
`lk_ctor_get_uint64`, `c0_bm_bit_mask`, `lk_mix_hash32`, etc.) and collapsing the 17-19 call
alloc/free/RC chains (`c0_slab_{alloc,free}`, `lk_dec`, `lk_expr_mk_app`,
`lk_expr_instantiate_from`) while keeping max stack bound well below `4096`. -/
def mkLkRtInlPlan (M : LeanQbe.T.Module) : InlPlan := Id.run do
  let tinyLeaves : List Sym := [
    "lk_box", "lk_unbox", "lk_is_scalar", "lk_obj_tag",
    "lk_is_persistent", "lk_is_exclusive", "lk_is_exclusive_obj", "lk_is_likely_unshared",
    "lk_ctor_num_objs", "lk_ctor_get", "lk_ctor_set",
    "lk_ctor_get_uint8", "lk_ctor_set_uint8", "lk_ctor_get_uint32", "lk_ctor_set_uint32",
    "lk_ctor_get_uint64", "lk_ctor_set_uint64",
    "lk_array_size", "lk_array_get", "lk_array_set", "lk_string_size", "lk_string_byte_at",
    "lk_list_nil", "lk_list_is_nil", "lk_list_head", "lk_list_tail",
    "lk_expr_data", "lk_expr_hash", "lk_expr_approx_depth",
    "lk_expr_has_fvar", "lk_expr_has_mvar", "lk_expr_has_expr_mvar",
    "lk_expr_has_level_mvar", "lk_expr_has_level_param",
    "lk_expr_loose_bvar_range", "lk_expr_has_loose_bvars", "lk_expr_is_ground",
    "lk_level_data", "lk_level_hash", "lk_level_has_mvar", "lk_level_has_param",
    "lk_name_hash", "lk_up_is_ptr", "lk_up_name_hash", "lk_up_trie_elem_key",
    "lk_mix_hash", "lk_mix_hash32", "lk_hash_u64", "lk_hash_pair", "lk_rep_hash",
    "lk_cinfo_kind", "lk_cinfo_val", "lk_cval_name", "lk_cval_type", "lk_cinfo_to_cval",
    "lk_cinfo_name", "lk_cinfo_type",
    "c0_bm_bit_mask", "c0_bm_first_bit", "c0_pages_to_order"
  ]
  let targeted : List (Sym × List Sym) := [
    ("c0_slab_alloc", ["c0_slab_stride", "lk_popcnt64_swar"]),
    ("c0_slab_free", ["c0_slab_stride", "c0_slab_count", "c0_slab_recip", "lk_popcnt64_swar"]),
    ("c0_malloc", ["c0_size_to_class", "c0_slab_alloc"]),
    ("c0_mheap_malloc", ["c0_malloc"]),
    ("c0_try_free", ["c0_slab_free"]),
    ("c0_mheap_try_free", ["c0_mheap_find_region", "c0_try_free"]),
    ("c0_mheap_free", ["c0_mheap_try_free"]),
    ("lk_inc", ["lk_inc_n"]),
    ("lk_dec_child", ["lk_del_push"]),
    ("lk_drop_children", ["lk_dec_child"]),
    ("lk_dec", ["lk_drop_children", "c0_mheap_free"]),
    ("lk_alloc_ctor", ["c0_mheap_malloc"]),
    ("lk_expr_mk_app", ["lk_expr_mk_app_data", "lk_alloc_ctor"]),
    ("lk_expr_mk_lam", ["lk_alloc_ctor"]),
    ("lk_expr_mk_forall", ["lk_alloc_ctor"]),
    ("lk_expr_update_app", ["lk_expr_mk_app", "lk_inc"]),
    ("lk_expr_update_lam", ["lk_expr_mk_lam", "lk_inc"]),
    ("lk_expr_update_forall", ["lk_expr_mk_forall", "lk_inc"]),
    ("lk_expr_instantiate_from",
      ["lk_inc", "lk_rep_cache_init", "lk_rep_cache_lookup", "lk_rep_cache_insert",
       "lk_rep_cache_destroy", "lk_expr_update_app"]),
    ("lk_expr_instantiate_lparams",
      ["lk_inc", "lk_rep_cache_init", "lk_rep_cache_lookup", "lk_rep_cache_insert",
       "lk_rep_cache_destroy"]),
    ("lk_expr_shift_loose_bvars_core", ["lk_inc", "lk_rep_cache_lookup"]),
    ("lk_expr_map_find", ["lk_expr_hash", "lk_hash_u64"]),
    ("lk_expr_map_insert", ["lk_expr_hash", "lk_hash_u64", "lk_inc"]),
    ("lk_rep_cache_insert", ["lk_inc"]),
    ("lk_env_find_rt", ["lk_name_hash", "lk_inc"])
  ]
  let mut seen : List Sym := []
  let mut planRev : InlPlan := []
  for f in M.fns do
    let sites := exprCallSites [] (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))
    let called := sites.map Prod.fst
    let extra := (targeted.find? (fun p => p.1 == f.name)).map Prod.snd |>.getD []
    let wanted := (tinyLeaves ++ extra).eraseDups
    let chosen := wanted.filter fun c => seen.contains c && called.contains c
    if !chosen.isEmpty then
      planRev := (f.name, chosen) :: planRev
    seen := f.name :: seen
  return planRev.reverse

/-- Per-function step-by-step kernel proof (`inlineFnsPlan_cons_eq`, zero cascading reduction)
connecting `{pfx}MatMod.fns` to `({srcMod}.inlinePlan {plan}).fns` (`<= std3`). -/
def emitDirectInlineFlat (planNs : Lean.Name) (pfx : String)
    (planName srcModName srcWfName : Lean.Name) (srcFns : List Fn) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
  let planE := Lean.mkConst planName
  let srcModE := Lean.mkConst srcModName
  let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
  let matNs := planNs ++ Lean.Name.mkSimple s!"{pfx}Mat"
  let matModE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}MatMod")
  let srcTfs := srcFns.map reifyFn
  let n := srcTfs.length
  liftCoreM do
    let (srcFl, srcFn) ← InlineMeta.emitMatFnDefs (ns ++ Lean.Name.mkSimple s!"{pfx}SrcMat")
      srcTfs false
    let srcArr := srcFn.toArray
    let srcFlatNm := ns ++ Lean.Name.mkSimple s!"{pfx}SrcFlat"
    addCertDef srcFlatNm listFlatTy (InlineMeta.mkListLit .zero flatTy srcFl) false
    let srcFlatEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}SrcFlat_eq"
    let mapReifyE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
      tys.fnTy flatTy (Lean.mkConst ``reifyFn) srcFnsE
    addKernelEqThm srcFlatEqNm listFlatTy (Lean.mkConst srcFlatNm) mapReifyE .zero
    let srcListE := InlineMeta.mkListLit .one tys.fnTy srcFn
    let mapToFnE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst srcFlatNm)
    let srcMapEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}SrcList_map_eq"
    addKernelEqThm srcMapEqNm tys.listFnTy srcListE mapToFnE .one
    let srcFnsEqPrf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2])
      tys.listFnTy srcListE mapToFnE srcFnsE
      (Lean.mkConst srcMapEqNm)
      (Lean.mkApp4 (Lean.mkConst ``map_toFn_eq_of_reify_eq)
        srcFnsE (Lean.mkConst srcFlatNm) (Lean.mkConst srcWfName) (Lean.mkConst srcFlatEqNm))
    let srcFnsEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}SrcList_eq"
    addCertThm srcFnsEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy srcListE srcFnsE) srcFnsEqPrf
    let nilFn := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
    let mut candsNm := ns ++ Lean.Name.mkSimple s!"{pfx}_cands0"
    addCertDef candsNm tys.listFnTy nilFn false
    let mut candsNms : Array Lean.Name := #[candsNm]
    let mut stepNms : Array Lean.Name := #[]
    let mut outArr : Array Lean.Expr := #[]
    for i in [:n] do
      let sE := srcArr[i]!
      let outE := Lean.mkConst (matNs ++ `fn ++ Lean.Name.mkSimple s!"f{i}")
      outArr := outArr.push outE
      let candsE := Lean.mkConst candsNm
      let csE := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.selectPlanCands)
        planE candsE (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) sE)
      let rhsStep := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.renorm)
        (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Fn.inline) csE sE)
      let stNm := ns ++ Lean.Name.mkSimple s!"{pfx}_inl_step{i}"
      addKernelEqThm stNm tys.fnTy outE rhsStep .one
      stepNms := stepNms.push stNm
      let nextCandsNm := ns ++ Lean.Name.mkSimple s!"{pfx}_cands{i + 1}"
      let nextCandsE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy outE candsE
      addCertDef nextCandsNm tys.listFnTy nextCandsE false
      candsNm := nextCandsNm
      candsNms := candsNms.push candsNm
    let mut restSrcE := nilFn
    let mut restOutE := nilFn
    let mut accPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [2]) tys.listFnTy nilFn
    for revI in [:n] do
      let i := n - 1 - revI
      let sE := srcArr[i]!
      let outE := outArr[i]!
      let candsE := Lean.mkConst candsNms[i]!
      accPrf := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.inlineFnsPlan_cons_eq)
        #[planE, candsE, sE, outE, restSrcE, restOutE, Lean.mkConst stepNms[i]!, accPrf]
      restSrcE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy sE restSrcE
      restOutE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy outE restOutE
    let inlListRhs := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFn restSrcE
    let listInlEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}OutList_inl_eq"
    addCertThm listInlEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy restOutE inlListRhs) accPrf
    let matFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE
    let matFlatEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_outList_eq"
    addKernelEqThm matFlatEqNm tys.listFnTy matFnsE restOutE .one
    let inlModFnsE := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFn srcFnsE
    let congrFn := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFn
    let congPrf := Lean.mkApp6 (Lean.mkConst ``congrArg [2, 2])
      tys.listFnTy tys.listFnTy restSrcE srcFnsE congrFn (Lean.mkConst srcFnsEqNm)
    let p12 := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2])
      tys.listFnTy matFnsE restOutE inlListRhs
      (Lean.mkConst matFlatEqNm) (Lean.mkConst listInlEqNm)
    let pAll := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2])
      tys.listFnTy matFnsE inlListRhs inlModFnsE p12 congPrf
    let finalNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_inl_eq"
    addCertThm finalNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy matFnsE inlModFnsE) pAll

end

end LeanQbeTest.T.Lk3cFullKernelMeta
