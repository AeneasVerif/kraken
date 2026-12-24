/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckUnit
public import LeanQbe.T.Examples.NumOpt.Slvs.Build.KrawczykCheck.Flat
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk.SBatch00
public import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk.SBatch01
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckUnit
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeSlvs1Krawczyk`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
* Assembles `slvs1KrawczykX64Cert` (`33` fns across `2` `SBatch*` files).
* Emits `slvs1KrawczykImg` & `@[native_realization] slvs1KrawczykReal` via `qbe_realize`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Build.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

@[expose] public noncomputable def slvs1KrawczykX64Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert00, cert01, cert02, cert03, cert04, cert05, cert06, cert07, cert08, cert09,
   cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19]

public theorem slvs1KrawczykX64_fns_eq :
    slvs1KrawczykMod.fns = SegChunks.allFns slvs1KrawczykX64Segs := by
  rw [← slvs1KrawczykFlatMod_fns_eq]
  rfl

public theorem slvs1KrawczykX64_link :
    checkLinkList x64Layout [] (SegChunks.allChunks slvs1KrawczykX64Segs) = true := by
  t_kernel_rfl

/-- Full `33`-fn SysV x86-64 `LinkedCert` for `slvs1KrawczykMod`. -/
@[expose] public noncomputable def slvs1KrawczykX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      slvs1KrawczykMod [] [] 0 2048 :=
  LinkedCert.ofSegs slvs1KrawczykX64Segs slvs1KrawczykX64_fns_eq slvs1KrawczykX64_link

qbe_realize slvs1KrawczykUnit
  exports ["slvs1_expected_bytes", "slvs1_scratch_bytes", "slvs1_check_krawczyk_iv64"]
  (name := slvs1Krawczyk) (cert := slvs1KrawczykX64Cert) (imageShards := 6)

#assert_std3 slvs1KrawczykReal

end LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk
