/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Host Cert Shard H2 (`Bitblast` Core, `63` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
seg_cert! segA x64Target x64Layout x64LegalTarget x64LabelClean
  (bitblastFlatMod.fns.take 11)
  (hints := live)
  (ext := Bounds.extH2)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segB x64Target x64Layout x64LegalTarget x64LabelClean
  ((bitblastFlatMod.fns.drop 11).take 11)
  (hints := live)
  (ext := Bounds.extH2)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segC x64Target x64Layout x64LegalTarget x64LabelClean
  ((bitblastFlatMod.fns.drop 22).take 11)
  (hints := live)
  (ext := Bounds.extH2)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segD x64Target x64Layout x64LegalTarget x64LabelClean
  ((bitblastFlatMod.fns.drop 33).take 11)
  (hints := live)
  (ext := Bounds.extH2)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segE x64Target x64Layout x64LegalTarget x64LabelClean
  ((bitblastFlatMod.fns.drop 44).take 10)
  (hints := live)
  (ext := Bounds.extH2)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segF x64Target x64Layout x64LegalTarget x64LabelClean
  ((bitblastFlatMod.fns.drop 54).take 9)
  (hints := live)
  (ext := Bounds.extH2)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [segA, segB, segC, segD, segE, segF]

theorem fns_eq : bbCoreFns = seg.fns := by
  rw [bbCoreFns_eq_take, ← bitblastModule_fns, ← bitblastFlatMod_fns_eq]
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2
