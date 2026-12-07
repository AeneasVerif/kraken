/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.WasmFullFlat
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1a
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1b
import LeanQbe.T.FlatLemmas

/-! # Amd64 Host Cert Shard H1 (`WasmFull` Wrappers, `2` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [CertH1a.seg, CertH1b.seg]

theorem fns_eq : fullHostFns = seg.fns := by
  rw [← wasmFullFlatMod_fns_eq]
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1
