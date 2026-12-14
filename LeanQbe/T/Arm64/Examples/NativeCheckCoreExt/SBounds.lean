/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
meta import LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat

/-!
# Sharded Callee Stack Bounds & Legacy Hint Slice for `checkCoreExtMod` (Arm64)

Computes reverse-accumulated callee stack bounds (`ext0..ext59`) across the `60` slices of
`checkCoreExtMod` (`401` functions), and emits only `hints14` (`sbn_finish_mod` requires
`Spill.Cfg.legacy`); all other `58` slices use `(hints := live)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64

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
    throwError "SBounds (Arm64): expected 401 functions, got {flats.size}"
  let hintsFn := spillHintsFn armIsa
  let tasks := flats.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat armLegalTarget ef
    -- With the default `Spill.Cfg` hints the AArch64 call shuffle rejects `sbn_finish_mod`
    -- (`call: shuffle`); `Spill.Cfg.legacy` hints compile.
    let h := if tf.name == "sbn_finish_mod" then
        Spill.hints armIsa mf.toFn (cfg := Spill.Cfg.legacy)
      else hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut acc : List (SigEntry × Nat) := []
  let mut allHints : Array armIsa.Hints := #[]
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut i := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt armIsa armIsa.frame.raBytes [] 0 acc h ext with
    | none => throwError "SBounds (Arm64): bound check failed at {i} ({sig.1})"
    | some b =>
      if b > 2048 then
        throwError "SBounds (Arm64): stack bound {b} > 2048 at {sig.1}"
      acc := (sig, b) :: acc
      allHints := allHints.push h
      allPairs := allPairs.push (sig, b)
    i := i + 1
  let slices := cceSlices
  let listHintsTy := Lean.toTypeExpr (List armIsa.Hints)
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy
    for idx in [:slices.size] do
      let (a, b) := slices[idx]!
      if idx == 14 then
        let hs : List armIsa.Hints := (allHints.extract a b).toList
        addCertDef (ns ++ `hints14) listHintsTy (Lean.toExpr hs) true
      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse
      let cNm := ns ++ Name.mkSimple s!"extChunk{idx}"
      let eNm := ns ++ Name.mkSimple s!"ext{idx}"
      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true
      addCertDef eNm tys.listExtTy prevExtE true
      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst cNm) (Lean.mkConst eNm)

end

end

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
