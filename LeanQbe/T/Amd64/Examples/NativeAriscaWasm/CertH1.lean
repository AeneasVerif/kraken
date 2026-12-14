/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.WasmFullFlat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Host Cert Shard H1 (`WasmFull` Wrappers, `2` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! segA x64Target x64Layout x64LegalTarget x64LabelClean
  wasmFullFlatMod.flat.f0
  (hints := live) (ext := Bounds.extH0)
  (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
fn_cert! segB x64Target x64Layout x64LegalTarget x64LabelClean
  wasmFullFlatMod.flat.f1
  (hints := live) (ext := Bounds.extH1)
  (maxBound := 32768) (pruneExt := true) (staged := true)

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [segA, segB]

theorem fns_eq : fullHostFns = seg.fns := by
  rw [← wasmFullFlatMod_fns_eq]
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1
