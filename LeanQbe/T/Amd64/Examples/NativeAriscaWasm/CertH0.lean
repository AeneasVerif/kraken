/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.Flat
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0a
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0b
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0cPre
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0Mp
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0cPost
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0d
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0e
import LeanQbe.T.FlatLemmas

/-! # Amd64 Host Cert Shard H0 (`ariscaModule`, `24 + 1 + 20 = 45` fns, `0` `movups`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

@[expose] noncomputable def segPre : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [CertH0a.seg, CertH0b.seg, CertH0cPre.seg]

@[expose] noncomputable def segPost : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [CertH0cPost.seg, CertH0d.seg, CertH0e.seg]

theorem fns_pre_eq : ariscaModule.fns.take 24 = segPre.fns := by
  rw [← ariscaFlatMod_fns_eq]
  t_kernel_rfl

theorem mp_fn_eq : ariscaModule.fns[24]? = some CertH0Mp.f_mp.flat.toFn := by
  rw [← ariscaFlatMod_fns_eq]
  t_kernel_rfl

theorem fns_post_eq : ariscaModule.fns.drop 25 = segPost.fns := by
  rw [← ariscaFlatMod_fns_eq]
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0
