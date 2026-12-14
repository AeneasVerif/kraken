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
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
meta import LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat

/-!
# Sharded Callee Stack Bounds for `checkCoreExtMod` (Amd64)

Computes reverse-accumulated callee stack bounds (`ext0..ext59`) across the `60` slices of
`checkCoreExtMod` (`401` functions); register-allocation hints are synthesized live by each
`SBatch*` via `(hints := live)` so zero `Hints` literals are serialized into `.olean.private`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64

public section

meta section

open Lean Elab Command
open LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat

run_cmd do
  let ns ← getCurrNamespace
  let flats : Array TFlatFn :=
    (LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia.checkCoreExtMod.fns.map fun f =>
      ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray
  if flats.size != 401 then
    throwError "SBounds (Amd64): expected 401 functions, got {flats.size}"
  let hintsFn := spillHintsFn x64Isa
  let tasks := flats.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat x64LegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut acc : List (SigEntry × Nat) := []
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut i := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 acc h ext with
    | none => throwError "SBounds (Amd64): bound check failed at {i} ({sig.1})"
    | some b =>
      if b > 2048 then
        throwError "SBounds (Amd64): stack bound {b} > 2048 at {sig.1}"
      acc := (sig, b) :: acc
      allPairs := allPairs.push (sig, b)
    i := i + 1
  let slices := cceSlices
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy
    for idx in [:slices.size] do
      let (a, b) := slices[idx]!
      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse
      let cNm := ns ++ Name.mkSimple s!"extChunk{idx}"
      let eNm := ns ++ Name.mkSimple s!"ext{idx}"
      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true
      addCertDef eNm tys.listExtTy prevExtE true
      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst cNm) (Lean.mkConst eNm)

end

end

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
