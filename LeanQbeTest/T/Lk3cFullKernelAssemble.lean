/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainGen
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk3cFullKernelMeta
import LeanQbe.T.MainLemmas
meta import Lean
meta import LeanQbe.T.MainCertGen
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta

/-!
# Isolated `DirectCertGen` Assembler Taking Pre-Proved `AllFlat_eq` (`Lk3cFullKernelAssemble`)

100% arch-free (`0` Amd64 / `0` Arm64 / `0` `Accel/` imports) companion to `Lk3cFullKernelMeta`:
identical to `emitDirectAssemble` except it accepts a pre-proved `flatEqName : Lean.Name` from an
isolated `*RtFlat` module so peak RSS per Lean module stays strictly `< 18 GB` (`-m 24G` clean!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelAssemble

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Lk3cFullKernelAssemble leaked forbidden imports: {bad.toList}"

public section

open LeanQbe.T

/-- Pure public structural lexicographic comparison on `List Char` (100% kernel-reducible inside
`module` files without touching `String.decLt`). -/
@[expose] def listCharLt : List Char → List Char → Bool
  | [], _ :: _ => true
  | c1 :: t1, c2 :: t2 =>
    if Nat.blt c1.val.toNat c2.val.toNat then true
    else if Nat.blt c2.val.toNat c1.val.toNat then false
    else listCharLt t1 t2
  | _, _ => false

/-- Reversed-character string order (splits `"lk_*"` prefixes on the very first character!). -/
@[expose] def fastStrLt (a b : String) : Bool :=
  listCharLt a.toList.reverse b.toList.reverse

/-- Structurally-recursive balanced string BST for O(N log N) kernel `stringsNodup` proofs
(`<= 7.5 GB` peak RSS vs `> 24 GB` for quadratic `List` scans). -/
inductive FastStrBst where
  | leaf
  | branch (k : String) (v : Nat) (l r : FastStrBst)
  deriving Inhabited

/-- Structural lookup on `FastStrBst` (100% kernel-reducible inside `module` files). -/
@[expose] def FastStrBst.lookup (s : String) : FastStrBst → Nat
  | .leaf => 0
  | .branch k v l r =>
    if s == k then v
    else if fastStrLt s k then l.lookup s
    else r.lookup s

/-- Any left-inverse `f : α → Nat` mapping `xs[i] ↦ i` proves `xs.Nodup` in O(N) (`<= std3`). -/
theorem nodup_of_left_inv {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (k : Nat),
      (xs.zipIdx k).all (fun p => f p.1 == p.2) = true → xs.Nodup
  | [], _, _ => List.nodup_nil
  | _ :: xs, k, h => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_left_inv f xs (k + 1) h.2⟩
    intro hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hgi : (xs[i], k + 1 + i) ∈ xs.zipIdx (k + 1) := by
      have : (xs.zipIdx (k + 1))[i]'(by simp [hi]) = (xs[i], k + 1 + i) := by simp
      rw [← this]; exact List.getElem_mem _
    have hfi : f xs[i] = k + 1 + i := beq_iff_eq.mp (List.all_eq_true.mp h.2 _ hgi)
    have hfk : f xs[i] = k := h.1
    omega

/-- Lift an O(N log N) `FastStrBst` left-inverse check to `stringsNodup ss = true` (`<= std3`). -/
theorem stringsNodup_of_left_inv (f : String → Nat) (ss : List String)
    (h : (ss.zipIdx 0).all (fun p => f p.1 == p.2) = true) :
    stringsNodup ss = true := by
  have hnd : ss.Nodup := nodup_of_left_inv f ss 0 h
  have hinj : ∀ a b : String, a.toList.reverse = b.toList.reverse → a = b := fun a b hab => by
    have hrev : a.toList = b.toList := by
      have := congrArg List.reverse hab
      simpa using this
    exact String.ext_iff.mpr hrev
  exact listNodup_iff.mpr
    (List.Pairwise.map (fun s : String => s.toList.reverse)
      (fun _ _ hne heq => hne (hinj _ _ heq)) hnd)

/-- Generic O(1) proof that every name in `bs.map Prod.fst` is found by `lookupFnBound bs`
(`<= std3`, zero kernel string scans). -/
theorem all_lookupFnBound_map_fst (bs : List (Sym × Nat)) :
    (bs.map Prod.fst).all (fun nm => (lookupFnBound bs nm).isSome) = true := by
  refine List.all_eq_true.mpr fun nm hnm => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
  have hf : (bs.find? (fun q => q.1 == p.1)).isSome = true :=
    List.find?_isSome.mpr ⟨p, hp, beq_self_eq_true p.1⟩
  simpa [lookupFnBound] using hf

/-- Decomposed `checkCompileGenResult` proof eliminating quadratic kernel string scans (`<= std3`).
-/
theorem checkCompileGenResult_of_parts {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (code : List D) (bnds : List (Sym × Nat)) (maxB : Nat)
    (h1 : (bnds.map Prod.fst).all fnNameOk = true)
    (h2 : stringsNodup (bnds.map Prod.fst) = true)
    (h3 : progSmall code = true)
    (h4 : bnds.all (fun p => Nat.ble p.2 maxB) = true) :
    checkCompileGenResult label progSmall (.ok (code, bnds)) (bnds.map Prod.fst) [] [] maxB =
      true := by
  simp only [checkCompileGenResult, List.map_nil, List.append_nil, List.all_nil, Bool.and_true]
  rw [h1, h2, h3, h4, all_lookupFnBound_map_fst]
  rfl

end

public meta section

/-- Build a balanced literal `FastStrBst` expression for `ss` at elaboration time. -/
def mkFastStrBstExpr (ss : List String) : Lean.Expr :=
  let rec chLt : List Char → List Char → Bool
    | [], _ :: _ => true
    | c1 :: t1, c2 :: t2 =>
      if Nat.blt c1.val.toNat c2.val.toNat then true
      else if Nat.blt c2.val.toNat c1.val.toNat then false
      else chLt t1 t2
    | _, _ => false
  let arr := ss.zipIdx.toArray.qsort (fun a b => chLt a.1.toList.reverse b.1.toList.reverse)
  let rec go (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => Lean.mkConst ``FastStrBst.leaf
    | f + 1 =>
      if lo >= hi then Lean.mkConst ``FastStrBst.leaf
      else
        let mid := (lo + hi) / 2
        let (k, v) := arr[mid]!
        Lean.mkApp4 (Lean.mkConst ``FastStrBst.branch)
          (Lean.toExpr k) (Lean.mkNatLit v) (go f lo mid) (go f (mid + 1) hi)
  go (arr.size + 1) 0 arr.size

open Lean Elab Command
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-- Assemble a `DirectCertGen` certificate on `sourceModName` using a pre-proved `flatEqName :
AllFlat = sourceMod.fns.map reifyFn` theorem so `AllFlat_eq` and `checkCompileGenResult` never
share a single Lean kernel WHNF cache. -/
def emitDirectAssembleWithFlat (planNs : Lean.Name) (pfx : String) (shardOf : Nat → Lean.Name)
    (targName ctxName isaName ext0Name sourceModName wfThmName flatEqName : Lean.Name)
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
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let extExpr := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
        (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
          (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
            tys.fnTy bndPairTy extPairTy zipLam gf gb))
        extLo
      let pred := Lean.Expr.lam `e tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy
          (Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
            #[ctxE, isaE, raE, Lean.Expr.bvar 0, exitsNil, nXE, accFs, accHs])
          (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
            (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
              listDirTy tys.listBoundsTy accC accB)))
        .default
      let extSym := Lean.mkApp4 (Lean.mkConst ``Eq.symm [.one]) tys.listExtTy extExpr extHi extNextG
      let accPrfRew := Lean.mkApp6 (Lean.mkConst ``Eq.ndrec [.zero, .one])
        tys.listExtTy extHi pred accPrf extExpr extSym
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
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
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
        srcFnsE allFlatE (Lean.mkConst wfThmName) (Lean.mkConst flatEqName))
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_eq"
    addCertThm fnsEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) srcFnsE)
      fnsEqPrf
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
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE]
    let certVal := Lean.mkAppN (Lean.mkConst ``castDirectCertGenModule)
      #[targE, ctxE, matModE, srcModE, ext0E, exitsNil, nXE, maxBE,
        Lean.mkConst matCertNm, Lean.mkConst modEqNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{pfx}Cert"
    addCertDef certNm certTy certVal false
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen.code)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE, Lean.mkConst certNm]
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}Cert_code_eq") certCodeTy certCodePrf

end

end LeanQbeTest.T.Lk3cFullKernelAssemble
