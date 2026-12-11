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

/-!
# Sharded Live Hints & Stack Bounds for `checkCoreExtMod` (Arm64)

Computes live register-allocation hints (`hints0..hints59`) and reverse-accumulated
callee stack bounds (`ext0..ext59`) across the `60` slices of
`checkCoreExtMod` (`401` functions), so parallel cert shards compile without `MainHints`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64

public section

meta section

open Lean Elab Command

instance : Lean.ToExpr ArmBrCond where
  toTypeExpr := Lean.mkConst ``LeanQbe.T.Arm64.ArmBrCond
  toExpr
    | .cond c => mkApp (Lean.mkConst ``LeanQbe.T.Arm64.ArmBrCond.cond) (Lean.toExpr c)
    | .cbz w r =>
      mkApp2 (Lean.mkConst ``LeanQbe.T.Arm64.ArmBrCond.cbz) (Lean.toExpr w) (Lean.toExpr r)
    | .cbnz w r =>
      mkApp2 (Lean.mkConst ``LeanQbe.T.Arm64.ArmBrCond.cbnz) (Lean.toExpr w) (Lean.toExpr r)
    | .tbz w r b =>
      mkApp3 (Lean.mkConst ``LeanQbe.T.Arm64.ArmBrCond.tbz)
        (Lean.toExpr w) (Lean.toExpr r) (Lean.toExpr b)
    | .tbnz w r b =>
      mkApp3 (Lean.mkConst ``LeanQbe.T.Arm64.ArmBrCond.tbnz)
        (Lean.toExpr w) (Lean.toExpr r) (Lean.toExpr b)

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
  let slices : Array (Nat × Nat) :=
    #[(0, 6), (6, 8), (8, 9), (9, 10), (10, 18), (18, 25), (25, 32), (32, 42), (42, 46),
      (46, 58), (58, 62), (62, 75), (75, 83), (83, 88), (88, 95), (95, 97), (97, 99), (99, 107),
      (107, 115), (115, 128), (128, 135), (135, 148), (148, 162), (162, 171), (171, 186),
      (186, 194), (194, 202), (202, 206), (206, 222), (222, 235), (235, 239), (239, 250),
      (250, 262), (262, 268), (268, 270), (270, 275), (275, 285), (285, 290), (290, 293),
      (293, 302), (302, 307), (307, 311), (311, 315), (315, 318), (318, 326), (326, 334),
      (334, 340), (340, 346), (346, 350), (350, 357), (357, 365), (365, 367), (367, 370),
      (370, 372), (372, 375), (375, 378), (378, 384), (384, 389), (389, 392), (392, 401)]
  let listHintsTy := Lean.toTypeExpr (List armIsa.Hints)
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy
    for idx in [:slices.size] do
      let (a, b) := slices[idx]!
      let hs : List armIsa.Hints := (allHints.extract a b).toList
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

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
