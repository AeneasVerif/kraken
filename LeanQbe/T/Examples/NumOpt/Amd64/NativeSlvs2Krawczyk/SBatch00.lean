/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

/-!
# `Slvs2Krawczyk` SysV x86-64 Cert Batch `SBatch00` (`00..15`, `[0..31)`, `31` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk
open scoped LeanQbe.T

private meta def allBounds : Array (SigEntry × Nat) := Id.run do
  let fns := LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck.slvs2KrawczykMod.fns.take 29
  let flats : Array TFlatFn :=
    (fns.map fun f => ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray
  let hintsFn := spillHintsFn x64Isa
  let tasks := flats.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat x64LegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut acc : List (SigEntry × Nat) := []
  let mut out : Array (SigEntry × Nat) := Array.mkEmpty stage1.size
  for (sig, h, ext) in stage1 do
    let b := match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 acc h ext with
      | some v => v
      | none => 0
    acc := (sig, b) :: acc
    out := out.push (sig, b)
  return out

private meta def extAt (n : Nat) : List (SigEntry × Nat) :=
  (allBounds.extract 0 n).toList.reverse

seg_cert! cert00 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice0
  (hints := live) (ext := extAt 0) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert01 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice1
  (hints := live) (ext := extAt 1) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert02 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice2
  (hints := live) (ext := extAt 2) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert03 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice3
  (hints := live) (ext := extAt 5) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert04 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice4
  (hints := live) (ext := extAt 6) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert05 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice5
  (hints := live) (ext := extAt 7) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert06 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice6
  (hints := live) (ext := extAt 8) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert07 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice7
  (hints := live) (ext := extAt 9) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert08 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice8
  (hints := live) (ext := extAt 15) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert09 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice9
  (hints := live) (ext := extAt 16) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert10 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice10
  (hints := live) (ext := extAt 17) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert11 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice11
  (hints := live) (ext := extAt 23) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert12 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice12
  (hints := live) (ext := extAt 26) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert13 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice13
  (hints := live) (ext := extAt 27) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert14 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice14
  (hints := live) (ext := extAt 28) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert15 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice15
  (hints := live) (ext := extAt 29) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk
