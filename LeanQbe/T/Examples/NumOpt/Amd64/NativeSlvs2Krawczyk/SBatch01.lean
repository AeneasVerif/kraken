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
# `Slvs2Krawczyk` SysV x86-64 Cert Batch `SBatch01` (`16..32`, `[31..56)`, `25` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk
open scoped LeanQbe.T

private meta def allBounds : Array (SigEntry × Nat) := Id.run do
  let fns := LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck.slvs2KrawczykMod.fns.take 55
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

seg_cert! cert16 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice16
  (hints := live) (ext := extAt 31) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert17 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice17
  (hints := live) (ext := extAt 32) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert18 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice18
  (hints := live) (ext := extAt 33) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert19 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice19
  (hints := live) (ext := extAt 34) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert20 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice20
  (hints := live) (ext := extAt 35) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert21 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice21
  (hints := live) (ext := extAt 36) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert22 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice22
  (hints := live) (ext := extAt 39) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert23 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice23
  (hints := live) (ext := extAt 40) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert24 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice24
  (hints := live) (ext := extAt 41) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert25 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice25
  (hints := live) (ext := extAt 42) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert26 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice26
  (hints := live) (ext := extAt 43) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert27 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice27
  (hints := live) (ext := extAt 47) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert28 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice28
  (hints := live) (ext := extAt 48) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert29 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice29
  (hints := live) (ext := extAt 52) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert30 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice30
  (hints := live) (ext := extAt 53) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert31 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice31
  (hints := live) (ext := extAt 54) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert32 x64Target x64Layout x64LegalTarget x64LabelClean fnSlice32
  (hints := live) (ext := extAt 55) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk
