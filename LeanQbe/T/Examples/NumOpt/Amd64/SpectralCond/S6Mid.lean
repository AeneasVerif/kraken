/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6Data
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.MainCertSegStaged
meta import LeanQbe.T.Examples.NumOpt.Src.Spectral.SpectralCond
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan

/-!
# Parallel Staged `S6` Shard B: Post-Cross `midStage` (`m5a..m5`), `Rega`, Bounds, & Meta

Verifies `decodeCrossPlans`, `pc5a`, `ct5b`, `m5c..m5`, `TFlat.ext`, `Rega.lowerFlatFn`,
`checkAndBoundExt`, and `checkCompileLit` for `bwen_spectral_build_banded_L` in parallel
with `S6Early` and `S6Post`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64

public section

meta section

open Lean Elab Command InlineMeta

private def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.bwenSpectralCondMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (18 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

private def s6MidAppF (fn : Name) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst fn) asArg rsArg x

private def s6MidPrivDef (nm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) nm
  addPrivCertDef pnm ty val
  return pnm

private def s6MidPrivEq (nm : Name) (ty lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) nm
  addKernelEqThm pnm ty lhs rhs .zero
  return pnm

private def s6MidPrivThm (nm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) nm
  addCertThm pnm ty val
  return pnm

private def s6SymBitsToExpr (w : Nat) : CondThreadOpt.SymBits w → Lean.Expr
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

private def s6BoolFactToExpr : CondThreadOpt.BoolFact → Lean.Expr
  | .varEq id b =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.varEq) (mkNatLit id) (Lean.toExpr b)
  | .cmpBits o w l r =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.cmpBits)
      (cmpOpToExpr o) (mkNatLit w) (s6SymBitsToExpr w l) (s6SymBitsToExpr w r)
  | .cmpBool o l r =>
    mkApp3 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.cmpBool)
      (cmpOpToExpr o) (argKToExpr .bool l) (argKToExpr .bool r)

mutual
private def s6CrossPlanToExpr : CondThreadOpt.CrossPlan → Lean.Expr
  | .leaf => Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.leaf
  | .node1 k =>
    mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node1) (s6CrossPlanToExpr k)
  | .node2 t e =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node2)
      (s6CrossPlanToExpr t) (s6CrossPlanToExpr e)
  | .jump tryInl =>
    mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.jump) (Lean.toExpr tryInl)
  | .group bfs inls bs k =>
    let bfTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact
    let listBfTy := mkApp (Lean.mkConst ``List [.zero]) bfTy
    let bfsE := mkExprList .zero listBfTy
      (bfs.map fun fs => mkExprList .zero bfTy (fs.map s6BoolFactToExpr))
    let inlsE := mkExprList .zero (Lean.mkConst ``Bool) (inls.map Lean.toExpr)
    mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.group)
      bfsE inlsE (s6CrossPlanBToExpr bs) (s6CrossPlanToExpr k)

private def s6CrossPlanBToExpr : CondThreadOpt.CrossPlanB → Lean.Expr
  | .nil => Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.nil
  | .cons b bs =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.cons)
      (s6CrossPlanToExpr b) (s6CrossPlanBToExpr bs)
end

private def s6EmitCrossStep (subNs : Name) (lAsE lRsE tfTy planC tfC : Lean.Expr)
    (valid : Bool) (outLit? : Option Lean.Expr) (outPubNm? : Option Name) :
    CoreM (Lean.Expr × Name) := do
  let boolTy := Lean.mkConst ``Bool
  let hVal ← s6MidPrivEq (subNs ++ `h_val) boolTy
    (mkApp4 (Lean.mkConst `LeanQbe.T.stagedValidateCrossPlan) lAsE lRsE planC tfC)
    (Lean.mkConst (if valid then ``Bool.true else ``Bool.false))
  let (outC, pf) ← match valid, outLit? with
    | true, some outLit =>
      let outC ← match outPubNm? with
        | some pnm =>
          addCertDef pnm tfTy outLit false
          pure (Lean.mkConst pnm)
        | none => Lean.mkConst <$> s6MidPrivDef (subNs ++ `s_out) tfTy outLit
      let hRw ← s6MidPrivEq (subNs ++ `h_rw) tfTy
        (mkApp4 (Lean.mkConst `LeanQbe.T.stagedRewriteCrossPlan) lAsE lRsE planC tfC) outC
      pure (outC, mkAppN (Lean.mkConst `LeanQbe.T.crossWithPlanFlat_eq_true)
        #[lAsE, lRsE, planC, tfC, outC, Lean.mkConst hVal, Lean.mkConst hRw])
    | false, _ =>
      let outC ← match outPubNm? with
        | some pnm =>
          addCertDef pnm tfTy tfC false
          pure (Lean.mkConst pnm)
        | none => pure tfC
      pure (outC, mkAppN (Lean.mkConst `LeanQbe.T.crossWithPlanFlat_eq_false)
        #[lAsE, lRsE, planC, tfC, Lean.mkConst hVal])
    | true, none => throwError "SpectralCond.S6Mid: missing outLit for valid CrossPlan"
  let stepTy := mkApp3 (Lean.mkConst ``Eq [.one]) tfTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.crossWithPlanFlat) lAsE lRsE planC tfC) outC
  let hStep ← s6MidPrivThm (subNs ++ `h_cwp) stepTy pf
  return (outC, hStep)

private def s6EmitPathCond (subNs outDefNm thmNm : Name) (lAsE lRsE tfTy tfC cp1C cp2C : Lean.Expr)
    (pc : EvalPathCondExpr) : CoreM Lean.Expr := do
  let boolTy := Lean.mkConst ``Bool
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let pairPlanTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy crossPlanTy
  let .groupPlans v1 midLit? v2 outLit? := pc
    | throwError "SpectralCond.S6Mid: expected groupPlans trace"
  let hHg ← s6MidPrivEq (subNs ++ `h_hg) boolTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.tflatHasGroup) lRsE tfC)
    (Lean.mkConst ``Bool.true)
  let (midC, h1) ← s6EmitCrossStep (subNs ++ `sw1) lAsE lRsE tfTy cp1C tfC v1 midLit? none
  let (outC, h2) ← s6EmitCrossStep (subNs ++ `sw2) lAsE lRsE tfTy cp2C midC v2 outLit?
    (some outDefNm)
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.pathCondOptFlatWith_eq_group)
    #[lAsE, lRsE, cp1C, cp2C, tfC, midC, outC, Lean.mkConst hHg, Lean.mkConst h1, Lean.mkConst h2]
  let somePair := mkApp2 (Lean.mkConst ``Option.some [.zero]) pairPlanTy
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy crossPlanTy cp1C cp2C)
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) tfTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.pathCondOptFlatWith) somePair lAsE lRsE tfC)
    outC
  addCertThm thmNm ty pf
  return outC

run_cmd do
  let ns ← getCurrNamespace
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.bwenSpectralCondMod.inlinePlan spectralCondInlPlan
  let some fFn := (inlMod.fns.drop 38).head?
    | throwError "SpectralCond.S6Mid: missing function 38"
  let some h := (liveHintsSlice spectralCondInlPlan 20 21).head?
    | throwError "SpectralCond.S6Mid: missing hints13 head"
  let f : TFlatFn := ⟨fFn.name, fFn.as, fFn.rs, reifyFunc fFn.body⟩
  let ef := earlyOptFlat f
  let mf := midStageFlatWith x64LegalTarget h.crossData ef
  let ext := TFlat.ext mf.body
  let prunedExt := pruneExtCallees ext.callees ext13
  let sd ← match evalStagedFnPass x64Isa x64LegalTarget x64Isa.frame.raBytes prunedExt
      [] 0 4096 h f none with
    | .ok v => pure v
    | .error e => throwError "SpectralCond.S6Mid: {e}"
  let some (p1, p2, some (p3, p4)) := sd.crossPlans?
    | throwError "SpectralCond.S6Mid: expected 4-plan crossPlans?"
  let some (m5d0Lit, m5dLit, pc5e) := sd.cleanTail?
    | throwError "SpectralCond.S6Mid: expected cleanTail?"
  let boolTy := Lean.mkConst ``Bool
  let natTy := Lean.mkConst ``Nat
  let isaE := Lean.mkConst ``LeanQbe.T.Amd64.x64Isa
  let ltE := Lean.mkConst ``LeanQbe.T.Amd64.x64LegalTarget
  let dirTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let excCodeTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
  let extTy := Lean.mkConst ``LeanQbe.T.Rega.Ext
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let pairPlanTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy crossPlanTy
  let optPairTy := mkApp (Lean.mkConst ``Option [.zero]) pairPlanTy
  let decInnerTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy optPairTy
  let decProdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy decInnerTy
  let decOptTy := mkApp (Lean.mkConst ``Option [.zero]) decProdTy
  let tys := mkCertTypes
  let efC := Lean.mkConst (ns ++ `s6_ef)
  let m4C := Lean.mkConst (ns ++ `s6_m4)
  let m5C := Lean.mkConst (ns ++ `s6_m5)
  let mfC := Lean.mkConst (ns ++ `s6_mf)
  let h0C := Lean.mkConst (ns ++ `s6_h0)
  let ext0C := Lean.mkConst (ns ++ `s6_ext0)
  let extC := Lean.mkConst (ns ++ `s6_ext)
  let rawC := Lean.mkConst (ns ++ `s6_raw)
  let codeC := Lean.mkConst (ns ++ `s6_code)
  let boundsC := Lean.mkConst (ns ++ `s6_bounds)
  let bndC := Lean.mkConst (ns ++ `s6_bnd)
  let lAsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) efC)
  let lRsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) efC)
  let aux := ns ++ `s6MidAux
  liftCoreM <| withOptions (fun o => Elab.async.set o false) do
    -- CrossPlans decode
    addCertDef (ns ++ `s6_cp1) crossPlanTy (s6CrossPlanToExpr p1) false
    addCertDef (ns ++ `s6_cp2) crossPlanTy (s6CrossPlanToExpr p2) false
    addCertDef (ns ++ `s6_cp3) crossPlanTy (s6CrossPlanToExpr p3) false
    addCertDef (ns ++ `s6_cp4) crossPlanTy (s6CrossPlanToExpr p4) false
    let cp1C := Lean.mkConst (ns ++ `s6_cp1)
    let cp2C := Lean.mkConst (ns ++ `s6_cp2)
    let cp3C := Lean.mkConst (ns ++ `s6_cp3)
    let cp4C := Lean.mkConst (ns ++ `s6_cp4)
    let cdE := mkApp4 (Lean.mkConst ``LeanQbe.T.Hints.crossData)
      (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Reg) isaE)
      (mkApp (Lean.mkConst ``LeanQbe.T.Isa.VReg) isaE)
      (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Cond) isaE) h0C
    let someP34 := mkApp2 (Lean.mkConst ``Option.some [.zero]) pairPlanTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy crossPlanTy cp3C cp4C)
    let decRhs := mkApp2 (Lean.mkConst ``Option.some [.zero]) decProdTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy decInnerTy cp1C
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy optPairTy cp2C someP34))
    addKernelEqThm (ns ++ `s6_hCd) decOptTy
      (mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.decodeCrossPlans) cdE) decRhs .zero
    -- pc5a
    let m5aC ← s6EmitPathCond (aux ++ `pc5a) (ns ++ `s6_m5a) (ns ++ `s6_hM5a)
      lAsE lRsE sd.tflatTyMidE m4C cp1C cp2C sd.pc5a
    -- ct5b
    addCertDef (ns ++ `s6_m5b) sd.tflatTyMidE sd.m5bLit false
    let m5bC := Lean.mkConst (ns ++ `s6_m5b)
    let prodTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) sd.tflatTyMidE boolTy
    let ctPf ← match sd.ct5bMidLit? with
      | some midLit =>
        let ct1C := Lean.mkConst (← s6MidPrivDef (aux ++ `ct1) sd.tflatTyMidE midLit)
        let h1 ← s6MidPrivEq (aux ++ `h_ct1) prodTy
          (s6MidAppF `LeanQbe.T.stagedCondThreadOnce1 lAsE lRsE m5aC)
          (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) sd.tflatTyMidE boolTy
            ct1C (Lean.mkConst ``Bool.true))
        let h2 ← s6MidPrivEq (aux ++ `h_ct2) sd.tflatTyMidE
          (s6MidAppF `LeanQbe.T.stagedCondThreadOnce2 lAsE lRsE ct1C) m5bC
        pure <| mkAppN (Lean.mkConst `LeanQbe.T.condThreadPassFlat_eq_true)
          #[lAsE, lRsE, m5aC, ct1C, m5bC, Lean.mkConst h1, Lean.mkConst h2]
      | none =>
        let h1 ← s6MidPrivEq (aux ++ `h_ct1) prodTy
          (s6MidAppF `LeanQbe.T.stagedCondThreadOnce1 lAsE lRsE m5aC)
          (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) sd.tflatTyMidE boolTy
            m5bC (Lean.mkConst ``Bool.false))
        pure <| mkAppN (Lean.mkConst `LeanQbe.T.condThreadPassFlat_eq_false)
          #[lAsE, lRsE, m5aC, m5bC, Lean.mkConst h1]
    addCertThm (ns ++ `s6_hM5b)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE
        (s6MidAppF ``LeanQbe.T.condThreadPassFlat lAsE lRsE m5aC) m5bC) ctPf
    -- m5c (tailDup)
    let m5c0C := Lean.mkConst (← s6MidPrivDef (aux ++ `m5c0) sd.tflatTyMidE sd.m5c0Lit)
    addCertDef (ns ++ `s6_m5c) sd.tflatTyMidE sd.m5cLit false
    let m5cC := Lean.mkConst (ns ++ `s6_m5c)
    let hM5c0 ← s6MidPrivEq (aux ++ `h_m5c0) sd.tflatTyMidE
      (mkApp4 (Lean.mkConst ``LeanQbe.T.dcePFlatCfg) (Lean.mkConst ``LeanQbe.T.OptConfig.o2)
        lAsE lRsE (s6MidAppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m5bC)) m5c0C
    let hM5c1 ← s6MidPrivEq (aux ++ `h_m5c1) sd.tflatTyMidE
      (s6MidAppF `LeanQbe.T.stagedTailDupOnly lAsE lRsE m5c0C) m5cC
    addCertThm (ns ++ `s6_hM5c)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE
        (s6MidAppF `LeanQbe.T.stagedTailDup lAsE lRsE m5bC) m5cC)
      (mkAppN (Lean.mkConst `LeanQbe.T.stagedTailDup_eq)
        #[lAsE, lRsE, m5bC, m5c0C, m5cC, Lean.mkConst hM5c0, Lean.mkConst hM5c1])
    -- Clean guards (hG, hP)
    let loopsE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatLoops) lRsE m5cC
    let sizeE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatSize) lRsE m5cC
    let gt0E := mkApp2 (Lean.mkConst ``decide)
      (mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTy (Lean.mkConst ``instLTNat) loopsE (mkNatLit 0))
      (mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) loopsE)
    let ge32E := mkApp2 (Lean.mkConst ``decide)
      (mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat) sizeE (mkNatLit 32))
      (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 32) sizeE)
    let ge400E := mkApp2 (Lean.mkConst ``decide)
      (mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat) sizeE (mkNatLit 400))
      (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 400) sizeE)
    addKernelEqThm (ns ++ `s6_hG) boolTy
      (mkApp2 (Lean.mkConst ``or) gt0E ge32E) (Lean.mkConst ``Bool.true) .zero
    addKernelEqThm (ns ++ `s6_hP) boolTy
      (mkApp2 (Lean.mkConst ``and) gt0E ge400E) (Lean.mkConst ``Bool.true) .zero
    -- m5d
    let m5d0C := Lean.mkConst (← s6MidPrivDef (aux ++ `m5d0) sd.tflatTyMidE m5d0Lit)
    addCertDef (ns ++ `s6_m5d) sd.tflatTyMidE m5dLit false
    let m5dC := Lean.mkConst (ns ++ `s6_m5d)
    let hM5d0 ← s6MidPrivEq (aux ++ `h_m5d0) sd.tflatTyMidE
      (s6MidAppF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE
        (s6MidAppF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
    let hM5d1 ← s6MidPrivEq (aux ++ `h_m5d1) sd.tflatTyMidE
      (s6MidAppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
        (s6MidAppF ``LeanQbe.T.OptFlatLoop.licmPureFlat lAsE lRsE m5d0C)) m5dC
    let m5dLhs := s6MidAppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
      (s6MidAppF ``LeanQbe.T.OptFlatLoop.licmPureFlat lAsE lRsE
        (s6MidAppF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE
          (s6MidAppF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE m5cC)))
    addCertThm (ns ++ `s6_hM5d)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE m5dLhs m5dC)
      (mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5d_eq)
        #[lAsE, lRsE, m5cC, m5d0C, m5dC, Lean.mkConst hM5d0, Lean.mkConst hM5d1])
    -- pc5e
    let m5eC ← s6EmitPathCond (aux ++ `pc5e) (ns ++ `s6_m5e) (ns ++ `s6_hM5e)
      lAsE lRsE sd.tflatTyMidE m5dC cp3C cp4C pc5e
    -- m5f + m5m
    let m5fC := Lean.mkConst (← s6MidPrivDef (aux ++ `m5f) sd.tflatTyMidE sd.m5fLit)
    let hM5f ← s6MidPrivEq (aux ++ `h_m5f) sd.tflatTyMidE
      (s6MidAppF `LeanQbe.T.stagedDceO2 lAsE lRsE
        (s6MidAppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m5eC)) m5fC
    let hM5m ← s6MidPrivEq (aux ++ `h_m5m) sd.tflatTyMidE
      (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE m5fC) m5C
    let m5Lhs := mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE
      (s6MidAppF `LeanQbe.T.stagedDceO2 lAsE lRsE
        (s6MidAppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m5eC))
    addCertThm (ns ++ `s6_hM5)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE m5Lhs m5C)
      (mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5_clean_eq)
        #[lAsE, lRsE, m5eC, m5fC, m5C, Lean.mkConst hM5f, Lean.mkConst hM5m])
    -- ext, lowerFlatFn, checkAndBoundExt, checkCompileLit
    addKernelEqThm (ns ++ `s6_hExt) extTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) mfC)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) mfC)) extC .zero
    addKernelEqThm (ns ++ `s6_hLow0) excCodeTy
      (mkApp4 (Lean.mkConst ``LeanQbe.T.Rega.lowerFlatFn) isaE h0C extC mfC)
      (mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) listDirTy rawC)
      .zero
    let optNatTy := mkApp (Lean.mkConst ``Option [.zero]) natTy
    let (raE, labelE) ← Meta.MetaM.run' do
      let frameE ← Meta.mkAppM ``LeanQbe.T.Isa.frame #[isaE]
      return (← Meta.mkAppM ``LeanQbe.T.FrameIsa.raBytes #[frameE],
        ← Meta.mkAppM ``LeanQbe.T.FrameIsa.label #[frameE])
    let nilSym := mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
    addKernelEqThm (ns ++ `s6_hBnd) optNatTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.checkAndBoundExt)
        #[isaE, raE, nilSym, mkNatLit 0, ext0C, h0C, extC])
      (mkApp2 (Lean.mkConst ``Option.some [.zero]) natTy bndC) .zero
    let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero])
      tys.fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) (Lean.mkConst (ns ++ `fnSlice13))
    let progSmallE := mkApp2 (Lean.mkConst ``LeanQbe.T.TargetLayout.progSmall)
      (Lean.mkConst ``LeanQbe.T.Amd64.x64Target) (Lean.mkConst ``LeanQbe.T.Amd64.x64Layout)
    let metaLhs := mkAppN (Lean.mkConst `LeanQbe.T.checkCompileLit)
      #[dirTy, labelE, progSmallE, codeC, boundsC, fnNamesE, nilSym, mkNatLit 4096]
    addKernelEqThm (ns ++ `s6_hMeta) boolTy metaLhs (Lean.mkConst ``Bool.true) .zero

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
