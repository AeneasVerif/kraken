/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Examples.LratBytes.Build.Flat

/-!
# Live Hints & Stack Bounds for `lratBytesModule` (SysV x64)

Computes live register-allocation `lratHints` and reverse-accumulated `lratAllExt` stack bounds
over materialized `lratBytesFlatMod` with zero `Targ` / `*Lemmas*` imports, so parallel cert
shards `LratBytesS0..S3` compile without `meta import *.Targ` or `MainHints`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let modFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
    (Lean.mkConst ``LeanQbe.T.Examples.LratBytes.Build.lratBytesFlatMod)
  let some (flatFns, _, _) ← liftTermElabM <| decodeFlatSliceExpr modFnsE
    | throwError "LratBytesBounds (Amd64): failed to decode lratBytesFlatMod.fns"
  if flatFns.length != 8 then
    throwError "LratBytesBounds (Amd64): expected 8 functions, got {flatFns.length}"
  let runs ← match makeSegCertLiveEvaluator x64Isa x64LegalTarget x64Isa.frame.raBytes
      [] [] 0 8 2048 0 false [] (spillHintsFn x64Isa) flatFns with
    | .ok rs => pure rs
    | .error e => throwError "LratBytesBounds (Amd64): {e}"
  let [r] := runs
    | throwError "LratBytesBounds (Amd64): expected 1 run, got {runs.length}"
  let some hintsLit := r.hintsLit?
    | throwError "LratBytesBounds (Amd64): missing hintsLit?"
  let listHintsTy := Lean.toTypeExpr (List x64Isa.Hints)
  let tys := mkCertTypes
  liftCoreM do
    addCertDef (ns ++ `lratHints) listHintsTy hintsLit true
    addCertDef (ns ++ `lratAllExt) tys.listExtTy r.data.finalExtLit true

end

end

end LeanQbe.T.Amd64
