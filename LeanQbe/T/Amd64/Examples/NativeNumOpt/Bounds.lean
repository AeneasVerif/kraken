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
meta import LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver

/-!
# Sharded Live Hints & Stack Bounds for `NumOpt` (`NativeNumOpt.Bounds`)

Computes live register-allocation hints (`hints0..hints13`) and reverse-accumulated
callee stack bounds (`ext0..ext13`) across all `14` slices
(`47` verified functions) in parallel with zero `*Lemmas*` imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T LeanQbe.T.Amd64

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let flats : Array TFlatFn :=
    (LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map fun f =>
      ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray
  if flats.size != 47 then
    throwError "NativeNumOpt.Bounds: expected 47 functions, got {flats.size}"
  let hintsFn := spillHintsFn x64Isa
  let tasks := flats.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat x64LegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut acc : List (SigEntry × Nat) := []
  let mut allHints : Array x64Isa.Hints := #[]
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut i := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 acc h ext with
    | none => throwError "NativeNumOpt.Bounds: bound check failed at {i} ({sig.1})"
    | some b =>
      if b > 4096 then
        throwError "NativeNumOpt.Bounds: stack bound {b} > 4096 at {sig.1}"
      acc := (sig, b) :: acc
      allHints := allHints.push h
      allPairs := allPairs.push (sig, b)
    i := i + 1
  let slices : Array (Nat × Nat) :=
    #[
      (0, 12), (12, 16), (16, 20), (20, 21), (21, 23), (23, 24), (24, 27), (27, 28), (28, 31),
      (31, 35), (35, 37), (37, 40), (40, 44), (44, 47)]
  let listHintsTy := Lean.toTypeExpr (List x64Isa.Hints)
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy
    for idx in [:slices.size] do
      let (a, b) := slices[idx]!
      let hs : List x64Isa.Hints := (allHints.extract a b).toList
      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse
      let hNm := ns ++ Name.mkSimple s!"hints{idx}"
      let cNm := ns ++ Name.mkSimple s!"extChunk{idx}"
      let eNm := ns ++ Name.mkSimple s!"ext{idx}"
      addCertDef hNm listHintsTy (Lean.toExpr hs) true
      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true
      addCertDef eNm tys.listExtTy prevExtE true
      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst cNm) (Lean.mkConst eNm)

end

end

end LeanQbe.T.Amd64.Examples.NativeNumOpt
