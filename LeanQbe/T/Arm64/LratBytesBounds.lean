/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LratBytesOracle
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.Examples.LratBytes.Build.Flat

/-!
# Stack Bounds for `lratBytesModule` (AArch64)

Computes reverse-accumulated `lratAllExt` stack bounds over materialized `lratBytesFlatMod`;
register-allocation hints are synthesized live by `LratBytesS` via `(hints := live)` so zero
`Hints` literals are serialized into `.olean.private`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let modFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
    (Lean.mkConst ``LeanQbe.T.Examples.LratBytes.Build.lratBytesFlatMod)
  let some (flatFns, _, _) ← liftTermElabM <| decodeFlatSliceExpr modFnsE
    | throwError "LratBytesBounds (Arm64): failed to decode lratBytesFlatMod.fns"
  if flatFns.length != 8 then
    throwError "LratBytesBounds (Arm64): expected 8 functions, got {flatFns.length}"
  let hintsList := LeanQbe.T.Arm64.LratBytesOracle.hints
  if hintsList.length != 8 then
    throwError "LratBytesBounds (Arm64): expected 8 oracle hints, got {hintsList.length}"
  let tasks := (flatFns.zip hintsList).toArray.map fun (tf, h) => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat armLegalTarget ef
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut acc : List (SigEntry × Nat) := []
  let mut i := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt armIsa armIsa.frame.raBytes [] 0 acc h ext with
    | none => throwError "LratBytesBounds (Arm64): bound check failed at {i} ({sig.1})"
    | some b =>
      if b > 2048 then
        throwError "LratBytesBounds (Arm64): stack bound {b} > 2048 at {sig.1}"
      acc := (sig, b) :: acc
    i := i + 1
  let tys := mkCertTypes
  liftCoreM do
    addCertDef (ns ++ `lratAllExt) tys.listExtTy (Lean.toExpr acc) true

end

end

end LeanQbe.T.Arm64
