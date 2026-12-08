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
meta import LeanQbe.T.Examples.Sundance.Check.Full

/-!
# Sharded Live Hints & Stack Bounds for `sundanceCheckModule` (Amd64)

Computes live register-allocation hints (`hints0..hints36`) and reverse-accumulated callee stack
bounds (`ext0..ext36`) across the `37` balanced slices of `sundanceCheckModule` (`145` functions)
with zero `Targ`/`*Lemmas*` imports, so parallel cert shards compile without `MainHints`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T LeanQbe.T.Amd64

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let flats : Array TFlatFn :=
    (LeanQbe.T.Examples.Sundance.Check.sundanceCheckModule.fns.map fun f =>
      ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray
  if flats.size != 145 then
    throwError "SBounds (Amd64): expected 145 functions, got {flats.size}"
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
    | none => throwError "SBounds (Amd64): bound check failed at {i} ({sig.1})"
    | some b =>
      if b > 2048 then
        throwError "SBounds (Amd64): stack bound {b} > 2048 at {sig.1}"
      acc := (sig, b) :: acc
      allHints := allHints.push h
      allPairs := allPairs.push (sig, b)
    i := i + 1
  let slices : Array (Nat × Nat) :=
    #[(0, 8), (8, 15), (15, 22), (22, 28), (28, 29), (29, 36), (36, 39), (39, 43), (43, 55),
      (55, 64), (64, 72), (72, 78), (78, 82), (82, 89), (89, 90), (90, 91), (91, 95), (95, 100),
      (100, 101), (101, 105), (105, 107), (107, 108), (108, 109), (109, 110), (110, 114),
      (114, 115), (115, 117), (117, 118), (118, 121), (121, 123), (123, 125), (125, 127),
      (127, 132), (132, 136), (136, 141), (141, 144), (144, 145)]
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

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
