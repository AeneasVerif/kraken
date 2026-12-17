/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Flat
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.RashomonUq.Cert`)

Assembles `bwenRashomonUqCert` (`24` fns: reuses `Convex.{cert00,cert01}` for the `18`
`iv64.h` functions plus `6` `RUQ1` cert shards `certRuq_0..certRuq_5`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open scoped LeanQbe.T

private meta def liveHintsSlice (plan : InlPlan) (a b : Nat) : List x64Isa.Hints :=
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq.bwenRashomonUqMod.inlinePlan plan
  let hintsFn := spillHintsFn x64Isa
  ((inlMod.fns.drop (18 + a)).take (b - a)).map fun f =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    { hintsFn mf.toFn with crossData := packed }

seg_cert! certRuq_0 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice0 (hints := live) (ext := ext0)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certRuq_1 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice1 (hints := live) (ext := ext1)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certRuq_2 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice2 (hints := liveHintsSlice ruqInlPlan 2 3) (ext := ext2)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certRuq_3 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := live) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certRuq_4 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := liveHintsSlice ruqInlPlan 4 5) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

seg_cert! certRuq_5 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice5 (hints := liveHintsSlice ruqInlPlan 5 6) (ext := ext5)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true)

@[expose] public noncomputable def ruqSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [Convex.cert00, Convex.cert01, certRuq_0, certRuq_1, certRuq_2, certRuq_3, certRuq_4, certRuq_5]

public theorem bwenRashomonUq_fns_eq :
    (bwenRashomonUqMod.inlinePlan ruqInlPlan).fns =
      SegChunks.allFns ruqSegs := by
  rw [← bwenRashomonUqFlatMod_fns_eq]
  dsimp only [ruqSegs, SegChunks.allFns, bwenRashomonUqFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenRashomonUq_link :
    checkLinkList x64Layout [] (SegChunks.allChunks ruqSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenRashomonUqCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (bwenRashomonUqMod.inlinePlan ruqInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs ruqSegs bwenRashomonUq_fns_eq bwenRashomonUq_link

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
