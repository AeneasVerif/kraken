/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Slvs.Build.KrawczykCheck.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck

/-!
# `Slvs1Krawczyk` AAPCS64 Arm64 Cert Batch `SBatch01` (`11..19`, `[19..33)`, `14` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs1Krawczyk

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.NumOpt.Slvs.Build.KrawczykCheck
open scoped LeanQbe.T

private meta def allBounds : Array (SigEntry × Nat) := Id.run do
  let fns := LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck.slvs1KrawczykMod.fns.take 32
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

seg_cert! cert11 armTarget armLayout armLegalTarget armLabelClean fnSlice11
  (hints := live) (ext := extAt 19) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert12 armTarget armLayout armLegalTarget armLabelClean fnSlice12
  (hints := live) (ext := extAt 20) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert13 armTarget armLayout armLegalTarget armLabelClean fnSlice13
  (hints := live) (ext := extAt 21) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert14 armTarget armLayout armLegalTarget armLabelClean fnSlice14
  (hints := live) (ext := extAt 22) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert15 armTarget armLayout armLegalTarget armLabelClean fnSlice15
  (hints := live) (ext := extAt 25) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert16 armTarget armLayout armLegalTarget armLabelClean fnSlice16
  (hints := live) (ext := extAt 26) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert17 armTarget armLayout armLegalTarget armLabelClean fnSlice17
  (hints := live) (ext := extAt 30) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

seg_cert! cert18 armTarget armLayout armLegalTarget armLabelClean fnSlice18
  (hints := live) (ext := extAt 31) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true)

seg_cert! cert19 armTarget armLayout armLegalTarget armLabelClean fnSlice19
  (hints := live) (ext := extAt 32) (chunkSize := 1) (maxDirs := 600) (maxBound := 2048)
  (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs1Krawczyk
