/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

/-!
# `Slvs2Krawczyk` AAPCS64 Arm64 Cert Batch `SBatch00` (`00..15`, `[0..31)`, `31` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk
open scoped LeanQbe.T

private meta def allBounds : Array (SigEntry × Nat) := Id.run do
  let fns := LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck.slvs2KrawczykMod.fns.take 29
  let flats : Array TFlatFn :=
    (fns.map fun f => ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray
  let hintsFn := spillHintsFn armIsa
  let tasks := flats.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat armLegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut acc : List (SigEntry × Nat) := []
  let mut out : Array (SigEntry × Nat) := Array.mkEmpty stage1.size
  for (sig, h, ext) in stage1 do
    let b := match checkAndBoundExt armIsa armIsa.frame.raBytes [] 0 acc h ext with
      | some v => v
      | none => 0
    acc := (sig, b) :: acc
    out := out.push (sig, b)
  return out

private meta def extAt (n : Nat) : List (SigEntry × Nat) :=
  (allBounds.extract 0 n).toList.reverse

seg_cert! cert00 armTarget armLayout armLegalTarget armLabelClean fnSlice0
  (hints := live) (ext := extAt 0) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert01 armTarget armLayout armLegalTarget armLabelClean fnSlice1
  (hints := live) (ext := extAt 1) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert02 armTarget armLayout armLegalTarget armLabelClean fnSlice2
  (hints := live) (ext := extAt 2) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert03 armTarget armLayout armLegalTarget armLabelClean fnSlice3
  (hints := live) (ext := extAt 5) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert04 armTarget armLayout armLegalTarget armLabelClean fnSlice4
  (hints := live) (ext := extAt 6) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert05 armTarget armLayout armLegalTarget armLabelClean fnSlice5
  (hints := live) (ext := extAt 7) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert06 armTarget armLayout armLegalTarget armLabelClean fnSlice6
  (hints := live) (ext := extAt 8) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert07 armTarget armLayout armLegalTarget armLabelClean fnSlice7
  (hints := live) (ext := extAt 9) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert08 armTarget armLayout armLegalTarget armLabelClean fnSlice8
  (hints := live) (ext := extAt 15) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert09 armTarget armLayout armLegalTarget armLabelClean fnSlice9
  (hints := live) (ext := extAt 16) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert10 armTarget armLayout armLegalTarget armLabelClean fnSlice10
  (hints := live) (ext := extAt 17) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert11 armTarget armLayout armLegalTarget armLabelClean fnSlice11
  (hints := live) (ext := extAt 23) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert12 armTarget armLayout armLegalTarget armLabelClean fnSlice12
  (hints := live) (ext := extAt 26) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert13 armTarget armLayout armLegalTarget armLabelClean fnSlice13
  (hints := live) (ext := extAt 27) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert14 armTarget armLayout armLegalTarget armLabelClean fnSlice14
  (hints := live) (ext := extAt 28) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert15 armTarget armLayout armLegalTarget armLabelClean fnSlice15
  (hints := live) (ext := extAt 29) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk
