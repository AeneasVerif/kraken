/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.S6Data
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
# Parallel Staged `S6` Shard A: `earlyOptFlat` & Pre-Cross `midStage` (`m0..m4`)

Verifies `wfCheck`, `earlyOptFlat s6_f0 = s6_ef`, `supportsSource`, and `m0..m4` for
`bwen_spectral_build_banded_L` in parallel with `S6Mid` and `S6Post`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64

public section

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

private def s6AppF (fn : Name) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst fn) asArg rsArg x

private def s6PrivDef (nm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) nm
  addPrivCertDef pnm ty val
  return pnm

private def s6PrivEq (nm : Name) (ty lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) nm
  addKernelEqThm pnm ty lhs rhs .zero
  return pnm

private def s6PrivThm (nm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) nm
  addCertThm pnm ty val
  return pnm

run_cmd do
  let ns ← getCurrNamespace
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.bwenSpectralCondMod.inlinePlan spectralCondInlPlan
  let some fFn := (inlMod.fns.drop 38).head?
    | throwError "SpectralCond.S6Early: missing function 38"
  let some h := (liveHintsSlice spectralCondInlPlan 20 21).head?
    | throwError "SpectralCond.S6Early: missing hints13 head"
  let f : TFlatFn := ⟨fFn.name, fFn.as, fFn.rs, reifyFunc fFn.body⟩
  let ef := earlyOptFlat f
  let mf := midStageFlatWith x64LegalTarget h.crossData ef
  let ext := TFlat.ext mf.body
  let prunedExt := pruneExtCallees ext.callees ext13
  let sd ← match evalStagedFnPass x64Isa x64LegalTarget x64Isa.frame.raBytes prunedExt
      [] 0 4096 h f none with
    | .ok v => pure v
    | .error e => throwError "SpectralCond.S6Early: {e}"
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let boolTy := Lean.mkConst ``Bool
  let ltE := Lean.mkConst ``LeanQbe.T.Amd64.x64LegalTarget
  let f0C := Lean.mkConst (ns ++ `s6_f0)
  let efC := Lean.mkConst (ns ++ `s6_ef)
  let e1C := Lean.mkConst (ns ++ `s6_e1)
  let m4C := Lean.mkConst (ns ++ `s6_m4)
  let fAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) f0C
  let fRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) f0C
  let fBodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) f0C
  let efAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) efC
  let efRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) efC
  let efBodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) efC
  let lAsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE efAsE
  let lRsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE efRsE
  let aux := ns ++ `s6EarlyAux
  liftCoreM <| withOptions (fun o => Elab.async.set o false) do
    addKernelEqThm (ns ++ `s6_hWf) boolTy
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true) .zero
    -- EarlyOpt staged proof
    let e0aNm ← s6PrivDef (aux ++ `e0a) sd.tflatTyE sd.e0aLit
    let e0Nm ← s6PrivDef (aux ++ `e0) sd.tflatTyE sd.e0Lit
    let e1a0Nm ← s6PrivDef (aux ++ `e1a0) sd.tflatTyE sd.e1a0Lit
    let e1a1Nm ← s6PrivDef (aux ++ `e1a1) sd.tflatTyE sd.e1a1Lit
    let e1aNm ← s6PrivDef (aux ++ `e1a) sd.tflatTyE sd.e1aLit
    let e1cNm ← s6PrivDef (aux ++ `e1c) sd.tflatTyE sd.e1cLit
    let e1bNm ← s6PrivDef (aux ++ `e1b) sd.tflatTyE sd.e1bLit
    let e0aLhs := s6AppF ``LeanQbe.T.OptFlatValue.gvnFlat fAsE fRsE
      (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE
        (s6AppF ``LeanQbe.T.OptFlatValue.canonFlat fAsE fRsE
          (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE fBodyE)))
    let hE0a ← s6PrivEq (aux ++ `h_e0a) sd.tflatTyE e0aLhs (Lean.mkConst e0aNm)
    let e0StepLhs := s6AppF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
      (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE (Lean.mkConst e0aNm))
    let hE0s ← s6PrivEq (aux ++ `h_e0s) sd.tflatTyE e0StepLhs (Lean.mkConst e0Nm)
    let hE0Pf := mkAppN (Lean.mkConst `LeanQbe.T.earlyCore_eq_staged)
      #[fAsE, fRsE, fBodyE, Lean.mkConst e0aNm, Lean.mkConst e0Nm,
        Lean.mkConst hE0a, Lean.mkConst hE0s]
    let e0C := Lean.mkConst e0Nm
    let e1a0C := Lean.mkConst e1a0Nm
    let e1a1C := Lean.mkConst e1a1Nm
    let e1aC := Lean.mkConst e1aNm
    let e1cC := Lean.mkConst e1cNm
    let e1bC := Lean.mkConst e1bNm
    let hg0E := mkApp2 (Lean.mkConst ``LeanQbe.T.hasAnyGroup) fRsE e0C
    let if0E := mkApp5 (Lean.mkConst ``ite [.one]) sd.tflatTyE
      (mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hg0E (Lean.mkConst ``Bool.true))
      (mkApp2 (Lean.mkConst ``instDecidableEqBool) hg0E (Lean.mkConst ``Bool.true))
      (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatCfg.ifOptFlat)
        (Lean.mkConst ``Bool.false) fAsE fRsE e0C) e0C
    let hE1a0 ← s6PrivEq (aux ++ `h_e1a0) sd.tflatTyE if0E e1a0C
    let hE1a1 ← s6PrivEq (aux ++ `h_e1a1) sd.tflatTyE
      (s6AppF ``LeanQbe.T.simplifyGroupFastFlat fAsE fRsE e1a0C) e1a1C
    let hE1a2 ← s6PrivEq (aux ++ `h_e1a2) sd.tflatTyE
      (mkApp5 (Lean.mkConst ``LeanQbe.T.peelFastWithFlat)
        (mkNatLit 24) (mkNatLit 40) fAsE fRsE e1a1C) e1aC
    let sgFn := mkApp2 (Lean.mkConst ``LeanQbe.T.simplifyGroupFastFlat) fAsE fRsE
    let pfSg := mkApp6 (Lean.mkConst ``Eq.trans [.one]) sd.tflatTyE
      (mkApp sgFn if0E) (mkApp sgFn e1a0C) e1a1C
      (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) sd.tflatTyE sd.tflatTyE
        if0E e1a0C sgFn (Lean.mkConst hE1a0)) (Lean.mkConst hE1a1)
    let peelFn := mkApp4 (Lean.mkConst ``LeanQbe.T.peelFastWithFlat)
      (mkNatLit 24) (mkNatLit 40) fAsE fRsE
    let pfE1a := mkApp6 (Lean.mkConst ``Eq.trans [.one]) sd.tflatTyE
      (mkApp peelFn (mkApp sgFn if0E)) (mkApp peelFn e1a1C) e1aC
      (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) sd.tflatTyE sd.tflatTyE
        (mkApp sgFn if0E) e1a1C peelFn pfSg) (Lean.mkConst hE1a2)
    let hE1a ← s6PrivThm (aux ++ `h_e1a)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyE
        (s6AppF `LeanQbe.T.stagedEarlyMid fAsE fRsE e0C) e1aC) pfE1a
    let hgaE := mkApp2 (Lean.mkConst ``LeanQbe.T.hasAnyGroup) fRsE e1aC
    let zpIfE := mkApp5 (Lean.mkConst ``ite [.one]) sd.tflatTyE
      (mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hgaE (Lean.mkConst ``Bool.true))
      (mkApp2 (Lean.mkConst ``instDecidableEqBool) hgaE (Lean.mkConst ``Bool.true))
      (mkApp3 (Lean.mkConst ``LeanQbe.T.TFlat.zeroPeelWith)
        (Lean.mkConst `LeanQbe.T.stagedZpCfg24) fRsE e1aC) e1aC
    let hE1c ← s6PrivEq (aux ++ `h_e1c) sd.tflatTyE zpIfE e1cC
    let hE1bs ← s6PrivEq (aux ++ `h_e1bs) sd.tflatTyE
      (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
        (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE e1cC)) e1bC
    let fcFn := Lean.mkLambda `x .default sd.tflatTyE
      (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
        (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE (Lean.mkBVar 0)))
    let pfE1b := mkApp6 (Lean.mkConst ``Eq.trans [.one]) sd.tflatTyE
      (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
        (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE zpIfE))
      (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
        (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE e1cC)) e1bC
      (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) sd.tflatTyE sd.tflatTyE
        zpIfE e1cC fcFn (Lean.mkConst hE1c)) (Lean.mkConst hE1bs)
    let hE1b ← s6PrivThm (aux ++ `h_e1b)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyE
        (s6AppF `LeanQbe.T.stagedEarlyZp fAsE fRsE e1aC) e1bC) pfE1b
    let hE1s ← s6PrivEq (aux ++ `h_e1s) sd.tflatTyE
      (mkApp4 (Lean.mkConst ``LeanQbe.T.dcePFlatCfg) (Lean.mkConst ``LeanQbe.T.OptConfig.o2)
        fAsE fRsE e1bC) e1C
    let hE1Pf := mkAppN (Lean.mkConst `LeanQbe.T.stagedEarlyTail_eq)
      #[fAsE, fRsE, e0C, e1aC, e1bC, e1C,
        Lean.mkConst hE1a, Lean.mkConst hE1b, Lean.mkConst hE1s]
    let efPf := mkAppN (Lean.mkConst `LeanQbe.T.earlyOptFlat_eq)
      #[f0C, e0C, e1C, hE0Pf, hE1Pf]
    addCertThm (ns ++ `s6_hEf)
      (mkApp3 (Lean.mkConst ``Eq [.one]) flatTy
        (mkApp (Lean.mkConst ``LeanQbe.T.earlyOptFlat) f0C) efC) efPf
    addKernelEqThm (ns ++ `s6_hSupp) boolTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlatFn.supportsSource) ltE efC)
      (Lean.mkConst ``Bool.true) .zero
    -- Pre-cross midStage (m0..m4)
    let pubDef (s : String) (lit : Lean.Expr) : CoreM Lean.Expr := do
      let nm := ns ++ Name.mkSimple s
      addCertDef nm sd.tflatTyMidE lit false
      return Lean.mkConst nm
    let m0C ← pubDef "s6_m0" sd.m0Lit
    let m1C ← pubDef "s6_m1" sd.m1Lit
    let m2aC ← pubDef "s6_m2a" sd.m2aLit
    let m2bC ← pubDef "s6_m2b" sd.m2bLit
    let m2C ← pubDef "s6_m2" sd.m2Lit
    let m3a0C := Lean.mkConst (← s6PrivDef (aux ++ `m3a0) sd.tflatTyMidE sd.m3a0Lit)
    let m3aC ← pubDef "s6_m3a" sd.m3aLit
    let m3cC := Lean.mkConst (← s6PrivDef (aux ++ `m3c) sd.tflatTyMidE sd.m3cLit)
    let m3bC ← pubDef "s6_m3b" sd.m3bLit
    let m3C ← pubDef "s6_m3" sd.m3Lit
    let m4a0C := Lean.mkConst (← s6PrivDef (aux ++ `m4a0) sd.tflatTyMidE sd.m4a0Lit)
    let m4aC ← pubDef "s6_m4a" sd.m4aLit
    let pubEq (s : String) (lhs rhs : Lean.Expr) : CoreM Unit :=
      addKernelEqThm (ns ++ Name.mkSimple s) sd.tflatTyMidE lhs rhs .zero
    pubEq "s6_hM0" (mkApp4 (Lean.mkConst ``LeanQbe.T.legalFlat) ltE efAsE efRsE efBodyE) m0C
    pubEq "s6_hM1" (s6AppF ``LeanQbe.T.OptFlatValue.copyFlat lAsE lRsE
      (s6AppF ``LeanQbe.T.OptFlatMem.divConstFlat lAsE lRsE
        (s6AppF ``LeanQbe.T.OptFlatValue.canonFlat lAsE lRsE
          (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m0C)))) m1C
    pubEq "s6_hM2a" (s6AppF `LeanQbe.T.stagedMemLoadGather lAsE lRsE m1C) m2aC
    pubEq "s6_hM2b" (s6AppF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE m2aC) m2bC
    pubEq "s6_hM2" (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
      (s6AppF ``LeanQbe.T.OptFlatMem.assumeBitsFlat lAsE lRsE m2bC)) m2C
    let hM3a0 ← s6PrivEq (aux ++ `h_m3a0) sd.tflatTyMidE
      (s6AppF ``LeanQbe.T.simplifyGroupFastFlat lAsE lRsE
        (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatCfg.ifOptFlat)
          (Lean.mkConst ``Bool.true) lAsE lRsE m2C)) m3a0C
    let hM3a1 ← s6PrivEq (aux ++ `h_m3a1) sd.tflatTyMidE
      (s6AppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
        (s6AppF ``LeanQbe.T.OptFlatCfg.deadLoadElimFlat lAsE lRsE
          (mkApp2 (Lean.mkConst ``LeanQbe.T.assumeElimFlat) lRsE m3a0C))) m3aC
    let m3aLhs := s6AppF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
      (s6AppF ``LeanQbe.T.OptFlatCfg.deadLoadElimFlat lAsE lRsE
        (mkApp2 (Lean.mkConst ``LeanQbe.T.assumeElimFlat) lRsE
          (s6AppF ``LeanQbe.T.simplifyGroupFastFlat lAsE lRsE
            (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatCfg.ifOptFlat)
              (Lean.mkConst ``Bool.true) lAsE lRsE m2C))))
    addCertThm (ns ++ `s6_hM3a)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE m3aLhs m3aC)
      (mkAppN (Lean.mkConst `LeanQbe.T.midStage_m3a_eq)
        #[lAsE, lRsE, m2C, m3a0C, m3aC, Lean.mkConst hM3a0, Lean.mkConst hM3a1])
    let hM3c ← s6PrivEq (aux ++ `h_m3c) sd.tflatTyMidE
      (mkApp3 (Lean.mkConst `LeanQbe.T.stagedCopyWiden) ltE lRsE m3aC) m3cC
    let hM3bs ← s6PrivEq (aux ++ `h_m3bs) sd.tflatTyMidE
      (mkApp4 (Lean.mkConst ``LeanQbe.T.addrRangeOptFlatWith)
        (mkApp (Lean.mkConst ``LeanQbe.T.LegalTarget.foldAddrDisp) ltE) lAsE lRsE m3cC) m3bC
    addCertThm (ns ++ `s6_hM3b)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE
        (mkApp4 (Lean.mkConst `LeanQbe.T.stagedCopyWidenAddrRange) ltE lAsE lRsE m3aC) m3bC)
      (mkAppN (Lean.mkConst `LeanQbe.T.stagedCopyWidenAddrRange_eq)
        #[ltE, lAsE, lRsE, m3aC, m3cC, m3bC, Lean.mkConst hM3c, Lean.mkConst hM3bs])
    pubEq "s6_hM3" (s6AppF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE m3bC) m3C
    let hM4a0 ← s6PrivEq (aux ++ `h_m4a0) sd.tflatTyMidE
      (s6AppF `LeanQbe.T.stagedLicm lAsE lRsE m3C) m4a0C
    let hM4as ← s6PrivEq (aux ++ `h_m4as) sd.tflatTyMidE
      (mkApp4 (Lean.mkConst ``LeanQbe.T.dcePFlatCfg) (Lean.mkConst ``LeanQbe.T.OptConfig.o2)
        lAsE lRsE m4a0C) m4aC
    addCertThm (ns ++ `s6_hM4a)
      (mkApp3 (Lean.mkConst ``Eq [.one]) sd.tflatTyMidE
        (s6AppF `LeanQbe.T.stagedLicmDce lAsE lRsE m3C) m4aC)
      (mkAppN (Lean.mkConst `LeanQbe.T.stagedLicmDce_eq)
        #[lAsE, lRsE, m3C, m4a0C, m4aC, Lean.mkConst hM4a0, Lean.mkConst hM4as])
    pubEq "s6_hM4" (s6AppF `LeanQbe.T.stagedLoopRot lAsE lRsE m4aC) m4C

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
