/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertSegStaged
meta import LeanQbe.T.Examples.NumOpt.Src.Spectral.SpectralCond
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan

/-!
# Shared Boundary Literals for Parallel Staged `S6` (`bwen_spectral_build_banded_L`)

Materializes the shared pass-boundary literals (`s6_e1`, `s6_ef`, `s6_m4`, `s6_m5`, `s6_mf`,
`s6_h0`, `s6_ext0`, `s6_ext`, `s6_raw`, `s6_code`, `s6_bounds`) so `S6Early`, `S6Mid`, and
`S6Post` verify their kernel `rfl` obligations in parallel under `build_bounded.sh -j 4`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64

public section

@[expose] public noncomputable def s6_f0 : TFlatFn := scFlatMod.flat.f20

meta section

open Lean Elab Command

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

run_cmd do
  let ns ← getCurrNamespace
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.bwenSpectralCondMod.inlinePlan spectralCondInlPlan
  let some fFn := (inlMod.fns.drop 38).head?
    | throwError "SpectralCond.S6Data: missing function 38"
  let some h := (liveHintsSlice spectralCondInlPlan 20 21).head?
    | throwError "SpectralCond.S6Data: missing hints13 head"
  let f : TFlatFn := ⟨fFn.name, fFn.as, fFn.rs, reifyFunc fFn.body⟩
  let ef := earlyOptFlat f
  let mf := midStageFlatWith x64LegalTarget h.crossData ef
  let ext := TFlat.ext mf.body
  let prunedExt := pruneExtCallees ext.callees ext13
  let sd ← match evalStagedFnPass x64Isa x64LegalTarget x64Isa.frame.raBytes prunedExt
      [] 0 4096 h f none with
    | .ok v => pure v
    | .error e => throwError "SpectralCond.S6Data: {e}"
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let isaE := Lean.mkConst ``LeanQbe.T.Amd64.x64Isa
  let ltE := Lean.mkConst ``LeanQbe.T.Amd64.x64LegalTarget
  let dirTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let hintTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let extTy := Lean.mkConst ``LeanQbe.T.Rega.Ext
  let tys := mkCertTypes
  let f0C := Lean.mkConst (ns ++ `s6_f0)
  let fAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) f0C
  let fRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) f0C
  liftCoreM do
    addCertDef (ns ++ `s6_e1) sd.tflatTyE sd.e1Lit false
    let efVal := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) fAsE fRsE (Lean.mkConst (ns ++ `s6_e1))
    addCertDef (ns ++ `s6_ef) flatTy efVal false
    let efC := Lean.mkConst (ns ++ `s6_ef)
    let lAsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) efC)
    let lRsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) efC)
    addCertDef (ns ++ `s6_m4) sd.tflatTyMidE sd.m4Lit false
    addCertDef (ns ++ `s6_m5) sd.tflatTyMidE sd.m5Lit false
    let mfVal := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) efC) lAsE lRsE (Lean.mkConst (ns ++ `s6_m5))
    addCertDef (ns ++ `s6_mf) flatTy mfVal false
    addCertDef (ns ++ `s6_h0) hintTy sd.hintLit false
    addCertDef (ns ++ `s6_ext0) tys.listExtTy (Lean.toExpr prunedExt) false
    addCertDef (ns ++ `s6_ext) extTy sd.extCtorLit false
    addCertDef (ns ++ `s6_raw) listDirTy sd.rawCodeLit false
    addCertDef (ns ++ `s6_code) listDirTy sd.codeLit false
    addCertDef (ns ++ `s6_bnd) tys.natTy (mkNatLit sd.bndNat) false
    let bndEntry := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy tys.natTy
      (Lean.toExpr f.name) (mkNatLit sd.bndNat)
    addCertDef (ns ++ `s6_bounds) tys.listBoundsTy
      (mkExprList .zero tys.symNatTy [bndEntry]) false

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
