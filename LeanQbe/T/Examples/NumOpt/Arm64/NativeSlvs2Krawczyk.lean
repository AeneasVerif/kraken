/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckUnit
public import LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk.Flat
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk.SBatch00
public import LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk.SBatch01
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckUnit
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeSlvs2Krawczyk`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
* Assembles `slvs2KrawczykArm64Cert` (`56` fns across `2` `SBatch*` files).
* Emits `slvs2KrawczykImg` & `@[native_realization] slvs2KrawczykReal` via `qbe_realize`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Build.Slvs2Krawczyk
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

@[expose] public noncomputable def slvs2KrawczykArm64Segs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert00, cert01, cert02, cert03, cert04, cert05, cert06, cert07, cert08, cert09,
   cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19,
   cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27, cert28, cert29,
   cert30, cert31, cert32]

public theorem slvs2KrawczykArm64_fns_eq :
    slvs2KrawczykMod.fns = SegChunks.allFns slvs2KrawczykArm64Segs := by
  rw [← slvs2KrawczykFlatMod_fns_eq]
  rfl

public theorem slvs2KrawczykArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks slvs2KrawczykArm64Segs) = true := by
  t_kernel_rfl

/-- Full `56`-fn AAPCS64 Arm64 `LinkedCert` for `slvs2KrawczykMod`. -/
@[expose] public noncomputable def slvs2KrawczykArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      slvs2KrawczykMod [] [] 0 2048 :=
  LinkedCert.ofSegs slvs2KrawczykArm64Segs slvs2KrawczykArm64_fns_eq slvs2KrawczykArm64_link

qbe_realize slvs2KrawczykUnit
  exports
    ["slvs2_ball_sin_cos", "slvs2_ball_asin", "slvs2_ball_acos", "slvs2_expected_bytes",
      "slvs2_scratch_bytes", "slvs2_check_krawczyk_iv64"]
  (name := slvs2Krawczyk) (cert := slvs2KrawczykArm64Cert) (imageShards := 10)

#assert_std3 slvs2KrawczykReal

end LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk
