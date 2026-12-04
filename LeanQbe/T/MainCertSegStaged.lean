/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainFlat
public meta import LeanQbe.T.MainCertInlineMeta

/-!
# Staged Per-Pass Kernel Certificate Elaborator (`MainCertSegStaged`)

ISA-generic meta evaluator and kernel equality emitter splitting single-function and
multi-function `compileModuleFlat` verification across `15` per-pass `TFlat` literal equalities
(`earlyOptFlat_eq`, `midStageFlat_eq`, `compileModuleFlat_single`, `compileModuleFlat_cons`) so
heavy functions and multi-function segments verify within default kernel heartbeats and `< 10 GiB`
RSS with zero `.olean` bloat (intermediate literals use `mkPrivateName` + `forceExpose := false`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta
open InlineMeta

/-- Pre-evaluated per-pass literal expressions for staged single-function kernel verification. -/
structure EvalStagedPassData where
  e0Lit : Lean.Expr
  e1Lit : Lean.Expr
  tflatTyE : Lean.Expr
  tflatTyMidE : Lean.Expr
  mLits : Array (String × Lean.Expr)
  extCtorLit : Lean.Expr
  hintLit : Lean.Expr
  codeLit : Lean.Expr
  crossPlans? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan ×
    Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
  bndNat : Nat
  sig : SigEntry
  deriving Inhabited

/-- Pre-evaluated per-pass literal expressions for staged single-function `SegChunks` emission. -/
structure EvalStagedFnData where
  md : EvalModuleData
  pass : EvalStagedPassData
  deriving Inhabited

/-- Evaluate a single `TFlatFn` with oracle hint `h` across all `earlyOptFlat` and `midStageFlat`
pass boundaries, returning `EvalStagedPassData` for staged kernel verification. -/
def evalStagedFnPass (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (h : I.Hints) (f : TFlatFn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalStagedPassData := do
  if !f.wfCheck then throw s!"{f.name}: flat wfCheck failed"
  let e0 := OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as
    (OptFlatValue.gvnFlat f.as (OptFlatValue.copyFlat f.as
      (OptFlatValue.canonFlat f.as (OptFlatValue.foldFlat f.as f.body)))))
  let e1 := OptFlatCfg.dcePFlat f.as (OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as
    (TFlat.zeroPeelWith { peelBudget := 24 }
      (peelFastFlat f.as (simplifyGroupFastFlat f.as
        (OptFlatCfg.ifOptFlat false f.as e0)) 24))))
  let ef : TFlatFn := ⟨f.name, f.as, f.rs, e1⟩
  if !ef.supportsSource lt then throw s!"{f.name}: unsupported source op for target"
  let as' := lt.legalSig ef.as
  let rs' := lt.legalSig ef.rs
  let m0 := legalFlat lt (as := ef.as) ef.body
  let m1 := OptFlatValue.copyFlat as' (OptFlatMem.divConstFlat as'
    (OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' m0)))
  let m2a := OptFlatMem.memLoadFlat as' m1
  let m2b := OptFlatValue.gvnFlat as' m2a
  let m2 := OptFlatValue.foldFlat as' (OptFlatMem.assumeBitsFlat as' m2b)
  let m3a := OptFlatValue.foldFlat as' (assumeElimFlat (OptFlatCfg.deadLoadElimFlat as'
    (simplifyGroupFastFlat as' (OptFlatCfg.ifOptFlat true as' m2))))
  let m3b := addrRangeOptFlatWith lt.foldAddrDisp as' m3a
  let m3 := OptFlatValue.gvnFlat as' m3b
  let m4a := OptFlatCfg.dcePFlat as' (licmFlat as' m3)
  let m4 := loopRotateFlat as' m4a
  let cp? := if h.crossData.isEmpty then none else CondThreadOpt.decodeCrossPlans h.crossData
  let p12? := cp?.map fun x => (x.1, x.2.1)
  let p34? := cp?.bind fun x => x.2.2
  let m5a := OptFlatPathCond.pathCondOptFlatWith p12? as' m4
  let m5b := condThreadPassFlat as' m5a
  let m5c := tailDupFlat as' (OptFlatCfg.dcePFlat as' (OptFlatValue.foldFlat as' m5b)) {}
  let doCleanPath := tflatLoops m5c > 0 && tflatSize m5c ≥ 400
  let m5d := if doCleanPath then
    OptFlatValue.foldFlat as' (OptFlatLoop.licmPureFlat as'
      (OptFlatMem.memLoadFlat as' (OptFlatValue.gvnFlat as' m5c)))
    else m5c
  let m5e := if doCleanPath then OptFlatPathCond.pathCondOptFlatWith p34? as' m5d else m5d
  let m5 :=
    if doCleanPath then
      mergeRetsFlat (OptFlatCfg.dcePFlat as' (OptFlatValue.foldFlat as' m5e))
    else
      mergeRetsFlat (lateTailCleanFlatWith p34? as' m5c)
  let mf : TFlatFn := ⟨ef.name, as', rs', m5⟩
  let ext := TFlat.ext mf.body
  let code ← match Rega.lowerFlatFn I h ext mf with
    | .ok c => .ok (I.postPair c)
    | .error e => .error s!"{f.name}: {e}"
  let bnd ← evalOneFnBoundCheck I raBytes exits nX maxBound ext0 f.name h ext
  let tflatTyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlat) (listTyToExpr f.rs)
  let tflatTyMidE := mkApp (Lean.mkConst ``LeanQbe.T.TFlat) (listTyToExpr rs')
  let mkM (lbl : String) (v : TFlat rs') : String × Lean.Expr :=
    (lbl, tflatToExpr rs' v)
  let mLits :=
    let base := #[
      mkM "m0" m0, mkM "m1" m1, mkM "m2a" m2a, mkM "m2b" m2b, mkM "m2" m2,
      mkM "m3a" m3a, mkM "m3b" m3b, mkM "m3" m3, mkM "m4a" m4a, mkM "m4" m4,
      mkM "m5a" m5a, mkM "m5b" m5b
    ]
    if doCleanPath then
      base ++ #[mkM "m5c" m5c, mkM "m5d" m5d, mkM "m5e" m5e, mkM "m5" m5]
    else
      base ++ #[mkM "m5" m5]
  let extCtorLit := mkApp2 (Lean.mkConst ``LeanQbe.T.Rega.Ext.mk)
    (listSigToExpr ext.callees) (listSymToExpr ext.exits)
  let hintsListE := Lean.toExpr [h]
  if !hintsListE.isAppOfArity ``List.cons 3 then
    throw "evalStagedFnPass: expected singleton hints list literal"
  return {
    e0Lit := tflatToExpr f.rs e0, e1Lit := tflatToExpr f.rs e1,
    tflatTyE, tflatTyMidE, mLits, extCtorLit,
    hintLit := hintsListE.getArg! 1, codeLit := Lean.toExpr code,
    crossPlans? := cp?, bndNat := bnd, sig := mf.sig
  }

/-- Evaluate a single `TFlatFn` with oracle hint `h` across all `earlyOptFlat` and `midStageFlat`
pass boundaries, returning `EvalStagedFnData` for staged singleton `SegChunks` verification. -/
def makeStagedFnEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String EvalStagedFnData :=
  fun fs => do
    let [f] := fs
      | throw s!"staged fn cert: expected singleton TFlatFn list, got {fs.length}"
    let [h] := hs
      | throw s!"staged fn cert: expected singleton hints list, got {hs.length}"
    let pass ← evalStagedFnPass I lt raBytes ext0 exits nX maxBound h f
    let mfSig : SigEntry := pass.sig
    let mf := midStageFlatWith lt h.crossData (earlyOptFlat f)
    let ext := TFlat.ext mf.body
    let code ← match Rega.lowerFlatFn I h ext mf with
      | .ok c => .ok (I.postPair c)
      | .error e => .error s!"{f.name}: {e}"
    let md ← evalLinkedChunksCore I raBytes ext0 exits nX 1 maxBound 0 pruneExt
      [(f.name, h, code, ext, mfSig)]
    return { md, pass }

/-- Build an ISA-erased per-function staged pass evaluator indexed by hint position `idx` and
accumulated callee table `extCallees`, suitable for a single `evalExpr` per `seg_cert!`. -/
def makeStagedPassRunner (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX maxBound : Nat) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData :=
  fun idx extCallees f => do
    let some h := hs[idx]?
      | throw s!"staged cert: hint index {idx} out of range ({hs.length})"
    evalStagedFnPass I lt raBytes extCallees exits nX maxBound h f

private def addPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

private def addPrivEq (declNm : Name) (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

private def addPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

private def appF (fn : Name) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst fn) asArg rsArg x

private def emitEarlyThms (auxNs : Name) (f0C : Lean.Expr) (sd : EvalStagedPassData) :
    CoreM (Lean.Expr × Name) := do
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let e0Nm ← addPrivDef (auxNs ++ `s_e0) sd.tflatTyE sd.e0Lit
  let e1Nm ← addPrivDef (auxNs ++ `s_e1) sd.tflatTyE sd.e1Lit
  let fAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) f0C
  let fRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) f0C
  let fBodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) f0C
  let efVal := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) fAsE fRsE (Lean.mkConst e1Nm)
  let efNm ← addPrivDef (auxNs ++ `s_ef) flatTy efVal
  let efC := Lean.mkConst efNm
  let e0Lhs := appF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
    (appF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE
      (appF ``LeanQbe.T.OptFlatValue.gvnFlat fAsE fRsE
        (appF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE
          (appF ``LeanQbe.T.OptFlatValue.canonFlat fAsE fRsE
            (appF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE fBodyE)))))
  let hE0 ← addPrivEq (auxNs ++ `h_e0) sd.tflatTyE e0Lhs (Lean.mkConst e0Nm)
  let e1Lhs := appF ``LeanQbe.T.OptFlatCfg.dcePFlat fAsE fRsE
    (appF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
      (appF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE
        (mkApp3 (Lean.mkConst ``LeanQbe.T.TFlat.zeroPeelWith)
          (Lean.mkConst `LeanQbe.T.stagedZpCfg24) fRsE
          (mkApp4 (Lean.mkConst ``LeanQbe.T.peelFastFlat) fAsE fRsE
            (appF ``LeanQbe.T.simplifyGroupFastFlat fAsE fRsE
              (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatCfg.ifOptFlat)
                (Lean.mkConst ``Bool.false) fAsE fRsE (Lean.mkConst e0Nm)))
            (mkNatLit 24)))))
  let hE1 ← addPrivEq (auxNs ++ `h_e1) sd.tflatTyE e1Lhs (Lean.mkConst e1Nm)
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.earlyOptFlat_eq)
    #[f0C, Lean.mkConst e0Nm, Lean.mkConst e1Nm, Lean.mkConst hE0, Lean.mkConst hE1]
  let ty := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) flatTy
    (mkApp (Lean.mkConst ``LeanQbe.T.earlyOptFlat) f0C) efC
  let hEfNm ← addPrivThm (auxNs ++ `h_ef) ty pf
  return (efC, hEfNm)

private def symBitsToExpr (w : Nat) : CondThreadOpt.SymBits w → Lean.Expr
  | .fkey k =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.SymBits.fkey) (mkNatLit w)
      (argKToExpr (.bits w) k)
  | .ext kind m w' _ src =>
    let kindE := match kind with
      | .zext => Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtKind.zext
      | .sext => Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtKind.sext
    let hleE := mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit w')
      (mkApp2 (Lean.mkConst ``Eq.refl [.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    mkApp5 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.SymBits.ext) kindE
      (mkNatLit m) (mkNatLit w') hleE (argKToExpr (.bits m) src)

private def boolFactToExpr : CondThreadOpt.BoolFact → Lean.Expr
  | .varEq id b =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.varEq) (mkNatLit id) (Lean.toExpr b)
  | .cmpBits o w l r =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.cmpBits)
      (cmpOpToExpr o) (mkNatLit w) (symBitsToExpr w l) (symBitsToExpr w r)
  | .cmpBool o l r =>
    mkApp3 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.cmpBool)
      (cmpOpToExpr o) (argKToExpr .bool l) (argKToExpr .bool r)

mutual
private def crossPlanToExpr : CondThreadOpt.CrossPlan → Lean.Expr
  | .leaf => Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.leaf
  | .node1 k => mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node1) (crossPlanToExpr k)
  | .node2 t e =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node2)
      (crossPlanToExpr t) (crossPlanToExpr e)
  | .jump tryInl =>
    mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.jump) (Lean.toExpr tryInl)
  | .group bfs inls bs k =>
    let bfTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact
    let listBfTy := mkApp (Lean.mkConst ``List [.zero]) bfTy
    let bfsE := mkExprList .zero listBfTy
      (bfs.map fun fs => mkExprList .zero bfTy (fs.map boolFactToExpr))
    let inlsE := mkExprList .zero (Lean.mkConst ``Bool) (inls.map Lean.toExpr)
    mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.group)
      bfsE inlsE (crossPlanBToExpr bs) (crossPlanToExpr k)

private def crossPlanBToExpr : CondThreadOpt.CrossPlanB → Lean.Expr
  | .nil => Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.nil
  | .cons b bs =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.cons)
      (crossPlanToExpr b) (crossPlanBToExpr bs)
end

private def emitMidThms (auxNs : Name) (isaE ltE efC h0C : Lean.Expr) (sd : EvalStagedPassData) :
    CoreM (Lean.Expr × Name) := do
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let mut mNms : Array Name := #[]
  for (lbl, lit) in sd.mLits do
    mNms := mNms.push (← addPrivDef (auxNs ++ Name.mkSimple s!"s_{lbl}") sd.tflatTyMidE lit)
  if mNms.size != 13 && mNms.size != 16 then
    throwError "emitMidThms: expected 13 or 16 mid-stage pass literals"
  let m0Nm := mNms[0]!; let m1Nm := mNms[1]!; let m2aNm := mNms[2]!
  let m2bNm := mNms[3]!; let m2Nm := mNms[4]!; let m3aNm := mNms[5]!
  let m3bNm := mNms[6]!; let m3Nm := mNms[7]!; let m4aNm := mNms[8]!
  let m4Nm := mNms[9]!; let m5aNm := mNms[10]!; let m5bNm := mNms[11]!
  let m5Nm := mNms[mNms.size - 1]!
  let efAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) efC
  let efRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) efC
  let efBodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) efC
  let lAsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE efAsE
  let lRsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE efRsE
  let mfVal := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) efC) lAsE lRsE (Lean.mkConst m5Nm)
  let mfNm ← addPrivDef (auxNs ++ `s_mf) flatTy mfVal
  let mfC := Lean.mkConst mfNm
  let mkEq (s : String) (lhs : Lean.Expr) (rhsNm : Name) :=
    addPrivEq (auxNs ++ Name.mkSimple s) sd.tflatTyMidE lhs (Lean.mkConst rhsNm)
  let crossDataE := mkApp4 (Lean.mkConst ``LeanQbe.T.Hints.crossData)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Reg) isaE)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.VReg) isaE)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Cond) isaE) h0C
  let decLhsE := mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.decodeCrossPlans) crossDataE
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let pairPlanTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy crossPlanTy
  let optPairPlanTy := mkApp (Lean.mkConst ``Option [.zero]) pairPlanTy
  let decInnerTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy optPairPlanTy
  let decProdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy decInnerTy
  let decOptTy := mkApp (Lean.mkConst ``Option [.zero]) decProdTy
  let mkSomePair (a b : Lean.Expr) :=
    mkApp2 (Lean.mkConst ``Option.some [.zero]) pairPlanTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy crossPlanTy a b)
  let mkNonePair := mkApp (Lean.mkConst ``Option.none [.zero]) pairPlanTy
  let hM0 ← mkEq "h_m0"
    (mkApp4 (Lean.mkConst ``LeanQbe.T.legalFlat) ltE efAsE efRsE efBodyE) m0Nm
  let hM1 ← mkEq "h_m1" (appF ``LeanQbe.T.OptFlatValue.copyFlat lAsE lRsE
    (appF ``LeanQbe.T.OptFlatMem.divConstFlat lAsE lRsE
      (appF ``LeanQbe.T.OptFlatValue.canonFlat lAsE lRsE
        (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m0Nm))))) m1Nm
  let hM2a ← mkEq "h_m2a"
    (appF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE (Lean.mkConst m1Nm)) m2aNm
  let hM2b ← mkEq "h_m2b"
    (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m2aNm)) m2bNm
  let hM2 ← mkEq "h_m2" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
    (appF ``LeanQbe.T.OptFlatMem.assumeBitsFlat lAsE lRsE (Lean.mkConst m2bNm))) m2Nm
  let hM3a ← mkEq "h_m3a" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
    (mkApp2 (Lean.mkConst ``LeanQbe.T.assumeElimFlat) lRsE
      (appF ``LeanQbe.T.OptFlatCfg.deadLoadElimFlat lAsE lRsE
        (appF ``LeanQbe.T.simplifyGroupFastFlat lAsE lRsE
          (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatCfg.ifOptFlat)
            (Lean.mkConst ``Bool.true) lAsE lRsE (Lean.mkConst m2Nm)))))) m3aNm
  let hM3b ← mkEq "h_m3b" (mkApp4 (Lean.mkConst ``LeanQbe.T.addrRangeOptFlatWith)
    (mkApp (Lean.mkConst ``LeanQbe.T.LegalTarget.foldAddrDisp) ltE) lAsE lRsE
    (Lean.mkConst m3aNm)) m3bNm
  let hM3 ← mkEq "h_m3"
    (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m3bNm)) m3Nm
  let hM4a ← mkEq "h_m4a" (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
    (appF ``LeanQbe.T.licmFlat lAsE lRsE (Lean.mkConst m3Nm))) m4aNm
  let hM4 ← mkEq "h_m4" (mkApp4 (Lean.mkConst ``LeanQbe.T.loopRotateFlat) lAsE lRsE
    (Lean.mkConst m4aNm) (Lean.mkConst ``LeanQbe.T.LoopRotate.defaultRotConfig)) m4Nm
  let pf ← match sd.crossPlans? with
  | none =>
    let hCd ← addPrivEq (auxNs ++ `h_cd) decOptTy decLhsE
      (mkApp (Lean.mkConst ``Option.none [.zero]) decProdTy)
    let hM5a ← mkEq "h_m5a"
      (appF ``LeanQbe.T.pathCondOptFlat lAsE lRsE (Lean.mkConst m4Nm)) m5aNm
    let hM5b ← mkEq "h_m5b"
      (appF ``LeanQbe.T.condThreadPassFlat lAsE lRsE (Lean.mkConst m5aNm)) m5bNm
    let pfMid ←
      if mNms.size == 16 then
        let m5cNm := mNms[12]!; let m5dNm := mNms[13]!; let m5eNm := mNms[14]!
        let hM5c ← mkEq "h_m5c" (mkApp4 (Lean.mkConst ``LeanQbe.T.tailDupFlat) lAsE lRsE
          (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
            (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m5bNm)))
          (Lean.mkConst ``LeanQbe.T.TailDup.defaultConfig)) m5cNm
        let loopsE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatLoops) lRsE (Lean.mkConst m5cNm)
        let sizeE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatSize) lRsE (Lean.mkConst m5cNm)
        let gt0E := mkApp2 (Lean.mkConst ``decide)
          (mkApp4 (Lean.mkConst ``GT.gt [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLTNat)
            loopsE (mkNatLit 0))
          (mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) loopsE)
        let ge32E := mkApp2 (Lean.mkConst ``decide)
          (mkApp4 (Lean.mkConst ``GE.ge [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
            sizeE (mkNatLit 32))
          (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 32) sizeE)
        let ge400E := mkApp2 (Lean.mkConst ``decide)
          (mkApp4 (Lean.mkConst ``GE.ge [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
            sizeE (mkNatLit 400))
          (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 400) sizeE)
        let hG ← addPrivEq (auxNs ++ `h_m5g) (Lean.mkConst ``Bool)
          (mkApp2 (Lean.mkConst ``or) gt0E ge32E) (Lean.mkConst ``Bool.true)
        let hP ← addPrivEq (auxNs ++ `h_m5p) (Lean.mkConst ``Bool)
          (mkApp2 (Lean.mkConst ``and) gt0E ge400E) (Lean.mkConst ``Bool.true)
        let hM5d ← mkEq "h_m5d" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
          (appF ``LeanQbe.T.OptFlatLoop.licmPureFlat lAsE lRsE
            (appF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE
              (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m5cNm))))) m5dNm
        let hM5e ← mkEq "h_m5e"
          (appF ``LeanQbe.T.pathCondOptFlat lAsE lRsE (Lean.mkConst m5dNm)) m5eNm
        let hM5 ← mkEq "h_m5" (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE
          (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
            (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m5eNm)))) m5Nm
        pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlat_eq_clean_path)
          #[ltE, efC, Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
            Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
            Lean.mkConst m4aNm, Lean.mkConst m4Nm, Lean.mkConst m5aNm, Lean.mkConst m5bNm,
            Lean.mkConst m5cNm, Lean.mkConst m5dNm, Lean.mkConst m5eNm,
            Lean.mkConst m5Nm, Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a,
            Lean.mkConst hM2b, Lean.mkConst hM2, Lean.mkConst hM3a, Lean.mkConst hM3b,
            Lean.mkConst hM3, Lean.mkConst hM4a, Lean.mkConst hM4, Lean.mkConst hM5a,
            Lean.mkConst hM5b, Lean.mkConst hM5c, Lean.mkConst hG, Lean.mkConst hP,
            Lean.mkConst hM5d, Lean.mkConst hM5e, Lean.mkConst hM5]
      else
        let hM5 ← mkEq "h_m5" (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE
          (appF ``LeanQbe.T.lateTailCleanFlat lAsE lRsE
            (mkApp4 (Lean.mkConst ``LeanQbe.T.tailDupFlat) lAsE lRsE
              (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
                (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m5bNm)))
              (Lean.mkConst ``LeanQbe.T.TailDup.defaultConfig)))) m5Nm
        pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlat_eq)
          #[ltE, efC, Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
            Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
            Lean.mkConst m4aNm, Lean.mkConst m4Nm, Lean.mkConst m5aNm, Lean.mkConst m5bNm,
            Lean.mkConst m5Nm, Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a,
            Lean.mkConst hM2b, Lean.mkConst hM2, Lean.mkConst hM3a, Lean.mkConst hM3b,
            Lean.mkConst hM3, Lean.mkConst hM4a, Lean.mkConst hM4, Lean.mkConst hM5a,
            Lean.mkConst hM5b, Lean.mkConst hM5]
    pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlatWith_eq_none)
      #[ltE, crossDataE, efC, mfC, Lean.mkConst hCd, pfMid]
  | some (p1, p2, p34?) =>
    let cp1Nm ← addPrivDef (auxNs ++ `s_cp1) crossPlanTy (crossPlanToExpr p1)
    let cp2Nm ← addPrivDef (auxNs ++ `s_cp2) crossPlanTy (crossPlanToExpr p2)
    let cp1C := Lean.mkConst cp1Nm
    let cp2C := Lean.mkConst cp2Nm
    let (p34Pair?, p34OptE) ← match p34? with
      | none => pure (none, mkNonePair)
      | some (p3, p4) =>
        let cp3Nm ← addPrivDef (auxNs ++ `s_cp3) crossPlanTy (crossPlanToExpr p3)
        let cp4Nm ← addPrivDef (auxNs ++ `s_cp4) crossPlanTy (crossPlanToExpr p4)
        let cp3C := Lean.mkConst cp3Nm
        let cp4C := Lean.mkConst cp4Nm
        pure (some (cp3C, cp4C), mkSomePair cp3C cp4C)
    let decRhsE := mkApp2 (Lean.mkConst ``Option.some [.zero]) decProdTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy decInnerTy cp1C
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy optPairPlanTy cp2C p34OptE))
    let hCd ← addPrivEq (auxNs ++ `h_cd) decOptTy decLhsE decRhsE
    let hM5a ← mkEq "h_m5a" (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.pathCondOptFlatWith)
      (mkSomePair cp1C cp2C) lAsE lRsE (Lean.mkConst m4Nm)) m5aNm
    let hM5b ← mkEq "h_m5b"
      (appF ``LeanQbe.T.condThreadPassFlat lAsE lRsE (Lean.mkConst m5aNm)) m5bNm
    if mNms.size == 16 then
      let some (cp3C, cp4C) := p34Pair?
        | throwError "emitMidThms: clean path requires decoded (p3, p4) plans"
      let m5cNm := mNms[12]!; let m5dNm := mNms[13]!; let m5eNm := mNms[14]!
      let hM5c ← mkEq "h_m5c" (mkApp4 (Lean.mkConst ``LeanQbe.T.tailDupFlat) lAsE lRsE
        (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
          (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m5bNm)))
        (Lean.mkConst ``LeanQbe.T.TailDup.defaultConfig)) m5cNm
      let loopsE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatLoops) lRsE (Lean.mkConst m5cNm)
      let sizeE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatSize) lRsE (Lean.mkConst m5cNm)
      let gt0E := mkApp2 (Lean.mkConst ``decide)
        (mkApp4 (Lean.mkConst ``GT.gt [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLTNat)
          loopsE (mkNatLit 0))
        (mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) loopsE)
      let ge32E := mkApp2 (Lean.mkConst ``decide)
        (mkApp4 (Lean.mkConst ``GE.ge [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
          sizeE (mkNatLit 32))
        (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 32) sizeE)
      let ge400E := mkApp2 (Lean.mkConst ``decide)
        (mkApp4 (Lean.mkConst ``GE.ge [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
          sizeE (mkNatLit 400))
        (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 400) sizeE)
      let hG ← addPrivEq (auxNs ++ `h_m5g) (Lean.mkConst ``Bool)
        (mkApp2 (Lean.mkConst ``or) gt0E ge32E) (Lean.mkConst ``Bool.true)
      let hP ← addPrivEq (auxNs ++ `h_m5p) (Lean.mkConst ``Bool)
        (mkApp2 (Lean.mkConst ``and) gt0E ge400E) (Lean.mkConst ``Bool.true)
      let hM5d ← mkEq "h_m5d" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
        (appF ``LeanQbe.T.OptFlatLoop.licmPureFlat lAsE lRsE
          (appF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE
            (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m5cNm))))) m5dNm
      let hM5e ← mkEq "h_m5e"
        (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.pathCondOptFlatWith)
          (mkSomePair cp3C cp4C) lAsE lRsE (Lean.mkConst m5dNm)) m5eNm
      let hM5 ← mkEq "h_m5" (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE
        (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
          (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m5eNm)))) m5Nm
      pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlatWith_eq_plans_clean)
        #[ltE, crossDataE, efC, cp1C, cp2C, cp3C, cp4C,
          Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
          Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
          Lean.mkConst m4aNm, Lean.mkConst m4Nm, Lean.mkConst m5aNm, Lean.mkConst m5bNm,
          Lean.mkConst m5cNm, Lean.mkConst m5dNm, Lean.mkConst m5eNm,
          Lean.mkConst m5Nm, Lean.mkConst hCd, Lean.mkConst hM0, Lean.mkConst hM1,
          Lean.mkConst hM2a, Lean.mkConst hM2b, Lean.mkConst hM2, Lean.mkConst hM3a,
          Lean.mkConst hM3b, Lean.mkConst hM3, Lean.mkConst hM4a, Lean.mkConst hM4,
          Lean.mkConst hM5a, Lean.mkConst hM5b, Lean.mkConst hM5c, Lean.mkConst hG,
          Lean.mkConst hP, Lean.mkConst hM5d, Lean.mkConst hM5e, Lean.mkConst hM5]
    else
      let hM5 ← mkEq "h_m5" (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE
        (mkApp4 (Lean.mkConst ``LeanQbe.T.lateTailCleanFlatWith) p34OptE lAsE lRsE
          (mkApp4 (Lean.mkConst ``LeanQbe.T.tailDupFlat) lAsE lRsE
            (appF ``LeanQbe.T.OptFlatCfg.dcePFlat lAsE lRsE
              (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m5bNm)))
            (Lean.mkConst ``LeanQbe.T.TailDup.defaultConfig)))) m5Nm
      pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlatWith_eq_plans)
        #[ltE, crossDataE, efC, cp1C, cp2C, p34OptE,
          Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
          Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
          Lean.mkConst m4aNm, Lean.mkConst m4Nm, Lean.mkConst m5aNm, Lean.mkConst m5bNm,
          Lean.mkConst m5Nm, Lean.mkConst hCd, Lean.mkConst hM0, Lean.mkConst hM1,
          Lean.mkConst hM2a, Lean.mkConst hM2b, Lean.mkConst hM2, Lean.mkConst hM3a,
          Lean.mkConst hM3b, Lean.mkConst hM3, Lean.mkConst hM4a, Lean.mkConst hM4,
          Lean.mkConst hM5a, Lean.mkConst hM5b, Lean.mkConst hM5]
  let ty := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) flatTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.midStageFlatWith) ltE crossDataE efC) mfC
  let hMfNm ← addPrivThm (auxNs ++ `h_mf) ty pf
  return (mfC, hMfNm)

private structure StagedFnStepOut where
  f0C : Lean.Expr
  efC : Lean.Expr
  mfC : Lean.Expr
  h0C : Lean.Expr
  extC : Lean.Expr
  codeE : Lean.Expr
  bndNat : Nat
  hWf : Name
  hEf : Name
  hSupp : Name
  hMf : Name
  hExt : Name
  hLow : Name
  hBnd : Name
  deriving Inhabited

private def emitStagedFnStep (fnNs : Name) (b : CertBaseEnv)
    (extE flatFnE codeE : Lean.Expr) (sd : EvalStagedPassData) :
    CoreM StagedFnStepOut := do
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let boolTy := Lean.mkConst ``Bool
  let f0Nm ← addPrivDef (fnNs ++ `s_f0) flatTy flatFnE
  let f0C := Lean.mkConst f0Nm
  let hWf ← addPrivEq (fnNs ++ `h_wf) boolTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true)
  let (efC, hEf) ← emitEarlyThms fnNs f0C sd
  let hSupp ← addPrivEq (fnNs ++ `h_supp) boolTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlatFn.supportsSource) b.ltE efC)
    (Lean.mkConst ``Bool.true)
  let h0Nm ← addPrivDef (fnNs ++ `s_h0)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) b.isaE) sd.hintLit
  let h0C := Lean.mkConst h0Nm
  let (mfC, hMf) ← emitMidThms fnNs b.isaE b.ltE efC h0C sd
  let extTy := Lean.mkConst ``LeanQbe.T.Rega.Ext
  let extNm ← addPrivDef (fnNs ++ `s_ext) extTy sd.extCtorLit
  let extC := Lean.mkConst extNm
  let hExt ← addPrivEq (fnNs ++ `h_ext) extTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) mfC)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) mfC)) extC
  let excCodeTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero])
    (Lean.mkConst ``String) b.listDirTy
  let hLow ← addPrivEq (fnNs ++ `h_low) excCodeTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.lowerFlatFnPost) b.isaE h0C extC mfC)
    (mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) b.listDirTy codeE)
  let optNatTy := mkApp (Lean.mkConst ``Option [.zero]) tys.natTy
  let hBnd ← addPrivEq (fnNs ++ `h_bnd) optNatTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.checkAndBoundExt)
      #[b.isaE, b.raE, b.exitsE, b.nXE, extE, h0C, extC])
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) tys.natTy (mkNatLit sd.bndNat))
  return {
    f0C, efC, mfC, h0C, extC, codeE, bndNat := sd.bndNat,
    hWf, hEf, hSupp, hMf, hExt, hLow, hBnd
  }

private def mkNextExtExpr (mfC extE : Lean.Expr) (bndNat : Nat) : Lean.Expr :=
  let tys := mkCertTypes
  let listTyTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty)
  let sigPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listTyTy listTyTy
  let sigPair := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listTyTy listTyTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) mfC)
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) mfC)
  let sigE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy sigPairTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) mfC) sigPair
  let entryE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
    sigE (mkNatLit bndNat)
  mkApp3 (Lean.mkConst ``List.cons [.zero]) tys.sigEntryNatTy entryE extE

private def mkSingleFlatPf (b : CertBaseEnv) (extE : Lean.Expr) (st : StagedFnStepOut) :
    Lean.Expr :=
  mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat_single)
    #[b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE,
      st.f0C, st.efC, st.mfC, st.h0C, st.extC, st.codeE, mkNatLit st.bndNat,
      Lean.mkConst st.hWf, Lean.mkConst st.hEf, Lean.mkConst st.hSupp, Lean.mkConst st.hMf,
      Lean.mkConst st.hExt, Lean.mkConst st.hLow, Lean.mkConst st.hBnd]

private def mkBoundEntryExpr (f0C : Lean.Expr) (bndNat : Nat) : Lean.Expr :=
  let tys := mkCertTypes
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy tys.natTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) (mkNatLit bndNat)

/-- Emit staged per-pass `compileModuleFlat` theorems (for a 1-fn or multi-fn chunk),
deriving `ac.cmNm` and `ac.metaNm` with zero `private def` leaks in any public theorem type. -/
def emitStagedChunkThms (chunkNs : Name) (b : CertBaseEnv) (ac : AcycChunkNames)
    (fnsBaseE flatFnsConstE : Lean.Expr) (fnsFlatEqNm : Name)
    (chunkFlatEs : Array Lean.Expr) (chunkFlats : Array TFlatFn)
    (fnIdx0 : Nat) (chunkExt : List (SigEntry × Nat))
    (evalFn : Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData) :
    CoreM Unit := do
  let k := chunkFlatEs.size
  if k == 0 || k != chunkFlats.size then
    throwError "emitStagedChunkThms: invalid chunk size ({k} vs {chunkFlats.size})"
  let some flatNm := ac.flatNm? | throwError "emitStagedChunkThms: missing flatNm"
  let some cmFlatNm := ac.cmFlatNm? | throwError "emitStagedChunkThms: missing cmFlatNm"
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let hintTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) b.isaE
  let boolTy := Lean.mkConst ``Bool
  let okPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) b.listDirTy tys.listBoundsTy
  let excTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let cmFlatLhs := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst flatNm, Lean.mkConst ac.hintsNm]
  let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) b.listDirTy tys.listBoundsTy
      (Lean.mkConst ac.codeNm) (Lean.mkConst ac.boundsNm))
  let cmFlatPubTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmFlatLhs cmRhs
  if k == 1 then
    let sd ← match evalFn fnIdx0 chunkExt chunkFlats[0]! with
      | .ok v => pure v | .error e => throwError "{e}"
    let st ← emitStagedFnStep chunkNs b (Lean.mkConst ac.extNm) chunkFlatEs[0]!
      (Lean.mkConst ac.codeNm) sd
    addCertThm cmFlatNm cmFlatPubTy (mkSingleFlatPf b (Lean.mkConst ac.extNm) st)
  else
    let mut curExtList := chunkExt
    let mut curExtE := Lean.mkConst ac.extNm
    let mut steps : Array StagedFnStepOut := #[]
    let mut stepExtEs : Array Lean.Expr := #[]
    for j in [:k] do
      let sd ← match evalFn (fnIdx0 + j) curExtList chunkFlats[j]! with
        | .ok v => pure v | .error e => throwError "{e}"
      let fnNs := chunkNs ++ Name.mkSimple s!"f{j}"
      let sCodeNm ← addPrivDef (fnNs ++ `s_code) b.listDirTy sd.codeLit
      let st ← emitStagedFnStep fnNs b curExtE chunkFlatEs[j]! (Lean.mkConst sCodeNm) sd
      stepExtEs := stepExtEs.push curExtE
      steps := steps.push st
      curExtList := (sd.sig, sd.bndNat) :: curExtList
      curExtE := mkNextExtExpr st.mfC curExtE st.bndNat
    let lastIdx := k - 1
    let stLast := steps[lastIdx]!
    let extLast := stepExtEs[lastIdx]!
    let mut tailFlatE := mkExprList .zero flatTy [stLast.f0C]
    let mut tailHintsE := mkExprList .zero hintTy [stLast.h0C]
    let mut tailCodeE := stLast.codeE
    let mut tailBoundsE := mkExprList .zero tys.symNatTy
      [mkBoundEntryExpr stLast.f0C stLast.bndNat]
    let tailTyOf (extE fE hE cE bE : Lean.Expr) : Lean.Expr :=
      let lhs := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat)
        #[b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE, fE, hE]
      let rhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) b.listDirTy tys.listBoundsTy cE bE)
      mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy lhs rhs
    let mut tailThmNm ← addPrivThm (chunkNs ++ Name.mkSimple s!"cm_tail_{lastIdx}")
      (tailTyOf extLast tailFlatE tailHintsE tailCodeE tailBoundsE)
      (mkSingleFlatPf b extLast stLast)
    for revIdx in [1:k] do
      let j := k - 1 - revIdx
      let st := steps[j]!
      let extE := stepExtEs[j]!
      let pf := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat_cons)
        #[b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE,
          st.f0C, st.efC, st.mfC, tailFlatE, st.h0C, tailHintsE,
          st.extC, st.codeE, mkNatLit st.bndNat, tailCodeE, tailBoundsE,
          Lean.mkConst st.hWf, Lean.mkConst st.hEf, Lean.mkConst st.hSupp, Lean.mkConst st.hMf,
          Lean.mkConst st.hExt, Lean.mkConst st.hLow, Lean.mkConst st.hBnd,
          Lean.mkConst tailThmNm]
      tailFlatE := mkApp3 (Lean.mkConst ``List.cons [.zero]) flatTy st.f0C tailFlatE
      tailHintsE := mkApp3 (Lean.mkConst ``List.cons [.zero]) hintTy st.h0C tailHintsE
      tailCodeE := mkApp3 (Lean.mkConst ``List.append [.zero]) b.dirTy st.codeE tailCodeE
      tailBoundsE := mkApp3 (Lean.mkConst ``List.cons [.zero]) tys.symNatTy
        (mkBoundEntryExpr st.f0C st.bndNat) tailBoundsE
      if j == 0 then
        addCertThm cmFlatNm cmFlatPubTy pf
      else
        tailThmNm ← addPrivThm (chunkNs ++ Name.mkSimple s!"cm_tail_{j}")
          (tailTyOf extE tailFlatE tailHintsE tailCodeE tailBoundsE) pf
  let sliceEqPf := if ac.isLast then
    mkAppN (Lean.mkConst `LeanQbe.T.map_drop_eq [.zero, .one])
      #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
        Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx]
  else
    mkAppN (Lean.mkConst `LeanQbe.T.map_slice_eq [.zero, .one])
      #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
        Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx, mkNatLit ac.fnCount]
  let cmLhs := mkAppN (Lean.mkConst ``LeanQbe.T.compileModule)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm]
  let cmTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmLhs cmRhs
  let cmVal := mkAppN (Lean.mkConst `LeanQbe.T.compileModule_of_flat_eq)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst flatNm, Lean.mkConst ac.hintsNm,
      Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm, sliceEqPf, Lean.mkConst cmFlatNm]
  addCertThm ac.cmNm cmTy cmVal
  let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero])
    tys.fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) (Lean.mkConst ac.fnsNm)
  let metaLhs := mkAppN (Lean.mkConst `LeanQbe.T.checkCompileLit)
    #[b.dirTy, b.labelE, b.progSmallE, Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm,
      fnNamesE, b.exitsE, b.maxBE]
  addKernelEqThm ac.metaNm boolTy metaLhs (Lean.mkConst ``Bool.true) .zero

/-- Emit a staged single-function `SegChunks` certificate using per-pass `TFlat` kernel
equalities (`emitStagedChunkThms`). -/
def emitStagedSegChunks (segNm auxNs : Name) (b : CertBaseEnv)
    (runFnsE flatBaseE : Lean.Expr) (fnsFlatEqNm : Name)
    (flatFnE : Lean.Expr) (sd : EvalStagedFnData) : CommandElabM Unit := do
  let some ch := sd.md.chunks.head?
    | throwError "emitStagedSegChunks: empty chunk list"
  let tys := mkCertTypes
  let ac ← emitAcycChunkDefs auxNs "c0" b.compileCert runFnsE b.listHintsTy b.listDirTy ch
    (some flatBaseE)
  liftCoreM <| emitStagedChunkThms auxNs b ac runFnsE flatBaseE fnsFlatEqNm
    #[flatFnE] #[default] 0 [] (fun _ _ _ => pure sd.pass)
  let chunkEntry ← liftCoreM <| emitAcycCompiledChunk b ac
  let chunkTy := mkAppN (Lean.mkConst `LeanQbe.T.CompiledChunk)
    #[b.targE, b.ltE, b.exitsE, b.nXE]
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
    (mkExprList 1 chunkTy [chunkEntry]) b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := mkAppN (Lean.mkConst `LeanQbe.T.chunksFns)
    #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
  let fnsEqProof := mkApp3 (Lean.mkConst `LeanQbe.T.slice_last_eq [1])
    tys.fnTy runFnsE (mkNatLit 0)
  let maxBProof := mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound_cons)
    #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE, chunkEntry,
      mkApp (Lean.mkConst ``List.nil [1]) chunkTy, mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE,
      mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound_nil)
        #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]]
  liftCoreM <| addCertThm fnsEqNm
    (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy runFnsE chunksFnsE) fnsEqProof
  let maxBLeProp ← liftTermElabM do
    let lhs := mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound)
      #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
    instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE])
  liftCoreM do
    addCertThm maxBLeNm maxBLeProp maxBProof
    let segTy := mkAppN (Lean.mkConst `LeanQbe.T.SegChunks)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
    let segVal := mkAppN (Lean.mkConst `LeanQbe.T.SegChunks.mk)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE,
        runFnsE, Lean.mkConst chunksNm, Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm]
    addCertDef segNm segTy segVal b.compileCert

end

end LeanQbe.T
