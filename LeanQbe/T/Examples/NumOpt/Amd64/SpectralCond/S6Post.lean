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
meta import LeanQbe.T.MainCertLayoutStaged
meta import LeanQbe.T.Examples.NumOpt.Src.Spectral.SpectralCond
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Flat
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan

/-!
# Parallel Staged `S6` Shard C: `BlockLayout.layoutDirs` (`x64Isa.postPair`)

Verifies `x64Isa.postPair s6_raw = s6_code` via `emitStagedPostPair` in parallel with
`S6Early` and `S6Mid`.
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

run_cmd do
  let ns ← getCurrNamespace
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.bwenSpectralCondMod.inlinePlan spectralCondInlPlan
  let some fFn := (inlMod.fns.drop 38).head?
    | throwError "SpectralCond.S6Post: missing function 38"
  let some h := (liveHintsSlice spectralCondInlPlan 20 21).head?
    | throwError "SpectralCond.S6Post: missing hints13 head"
  let f : TFlatFn := ⟨fFn.name, fFn.as, fFn.rs, reifyFunc fFn.body⟩
  let ef := earlyOptFlat f
  let mf := midStageFlatWith x64LegalTarget h.crossData ef
  let ext := TFlat.ext mf.body
  let rawCode ← match Rega.lowerFlatFn x64Isa h ext mf with
    | .ok c => pure c
    | .error e => throwError "SpectralCond.S6Post: {e}"
  let st? := evalLayoutStage (D := x64Isa.Directive) (C := x64Isa.Cond) x64LayoutOps rawCode
  let rawLit := Lean.toExpr rawCode
  let isaE := Lean.mkConst ``LeanQbe.T.Amd64.x64Isa
  let dirTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let toExprDirInst ← liftTermElabM <|
    Meta.synthInstance (mkApp (Lean.mkConst ``Lean.ToExpr [.zero]) listDirTy)
  let b : CertBaseEnv := {
    isaE, dirTy, listDirTy, toExprDirInst,
    targE := isaE, layoutE := isaE, ltE := isaE, clE := isaE,
    raE := mkNatLit 8, labelE := isaE, progSmallE := isaE,
    listHintsTy := isaE, toExprHintsInst := isaE,
    ext0E := isaE, exitsE := isaE, nXE := mkNatLit 0, maxBE := mkNatLit 4096,
    maxDirsE := mkNatLit 0, compileCert := false, compileExt := false
  }
  let rawC := Lean.mkConst (ns ++ `s6_raw)
  let codeC := Lean.mkConst (ns ++ `s6_code)
  liftCoreM <| withOptions (fun o => Elab.async.set o false) do
    let hPrivNm ← emitStagedPostPair (ns ++ `s6PostAux) b rawC codeC rawLit st?
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) isaE rawC) codeC
    addCertThm (ns ++ `s6_hLowP) ty (Lean.mkConst hPrivNm)

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
