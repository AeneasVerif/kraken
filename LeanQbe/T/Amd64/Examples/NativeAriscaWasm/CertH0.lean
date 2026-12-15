/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.Flat
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Host Cert Shard H0 (`ariscaModule`, `24 + 1 + 20 = 45` fns, `0` `movups`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0Mp

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

set_option maxRecDepth 2048 in
guest_o0_cert! f_mp ariscaFlatMod.flat.f24
  (hints := live) (ext := ext_ar_merge_products)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0Mp

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
seg_cert! segA x64Target x64Layout x64LegalTarget x64LabelClean
  (ariscaFlatMod.fns.take 9)
  («hints» := live)
  («ext» := Bounds.extH0)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segB x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 9).take 9)
  («hints» := live)
  («ext» := Bounds.extH0)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segCPre x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 18).take 6)
  («hints» := live)
  («ext» := Bounds.extH0)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segCPost x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 25).take 2)
  («hints» := live)
  («ext» := Bounds.extH0)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segD x64Target x64Layout x64LegalTarget x64LabelClean
  ((ariscaFlatMod.fns.drop 27).take 9)
  («hints» := live)
  («ext» := Bounds.extH0)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! segE x64Target x64Layout x64LegalTarget x64LabelClean
  (ariscaFlatMod.fns.drop 36)
  («hints» := live)
  («ext» := Bounds.extH0)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

@[expose] noncomputable def segPre : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [segA, segB, segCPre]

@[expose] noncomputable def segPost : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [segCPost, segD, segE]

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

end
