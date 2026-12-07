/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2a
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2b
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2c
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2d
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2e
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2f
import LeanQbe.T.FlatLemmas

/-! # Amd64 Host Cert Shard H2 (`Bitblast` Core, `63` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList
    [CertH2a.seg, CertH2b.seg, CertH2c.seg, CertH2d.seg, CertH2e.seg, CertH2f.seg]

theorem fns_eq : bbCoreFns = seg.fns := by
  rw [bbCoreFns_eq_take, ← bitblastModule_fns, ← bitblastFlatMod_fns_eq]
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2
