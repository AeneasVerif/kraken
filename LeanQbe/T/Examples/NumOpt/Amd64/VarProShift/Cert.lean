/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.VarProShift.Cert`)

Assembles `bwenVarProShiftCert` (`21` fns across `5` slices `cert00..cert04`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift.bwenVarProShiftMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop a).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! cert00 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! cert01 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert02 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := live) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert03 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := liveHintsSlice varProShiftInlPlan 19 20) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

seg_cert! cert04 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := liveHintsSlice varProShiftInlPlan 20 21) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

@[expose] public noncomputable def vpSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03, cert04]

public theorem bwenVarProShift_fns_eq :
    (VarProShift.bwenVarProShiftMod.inlinePlan varProShiftInlPlan).fns =
      SegChunks.allFns vpSegs := by
  rw [← bwenVarProShiftFlatMod_fns_eq]
  dsimp only [vpSegs, SegChunks.allFns, bwenVarProShiftFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenVarProShift_link :
    checkLinkList x64Layout [] (SegChunks.allChunks vpSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenVarProShiftCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (VarProShift.bwenVarProShiftMod.inlinePlan varProShiftInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs vpSegs bwenVarProShift_fns_eq bwenVarProShift_link

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
