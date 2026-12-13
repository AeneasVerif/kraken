/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Quartz.Sim.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free AArch64 `byteSem` Realization of `quartzSimCanaryUnit` (`Quartz.SimCertArm64`)

Pattern A AArch64 realization leaf (`0` `Amd64`/`X64` imports, `0` public `Arm64` exports,
`<= std3`): compiles `quartzSimCanaryUnit` via `linked_seg_cert!` + `arm64_image_check` against the
official Arm `ISA_A64_xml` decode semantics (`LeanQbe.T.Arm64.Native.byteSem`) and exports arch-free
`arm64ByteSem : NativeSem` and `@[native_realization] quartzSimRealArm64` so `SimDualArchTest`
composes `x86-64` and `AArch64` simultaneously with zero `_root_.Host` / `_root_.Directive`
collision.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbeTest.T.Quartz.SimCertArm64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz.Sim
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

#eval show Lean.CoreM Unit from do
  for m in (← Lean.getEnv).allImportedModuleNames do
    let s := m.toString
    if (s.splitOn "Amd64").length > 1 || (s.splitOn "X64").length > 1 then
      Lean.throwError s!"SimCertArm64 imported forbidden x86-64 module: {s}"

/-- Arch-free handle to `LeanQbe.T.Arm64.Native.byteSem` (official Arm `ISA_A64_xml`). -/
public def arm64ByteSem : NativeSem := byteSem

/-- `arm64ByteSem` targets `.aarch64`. -/
public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem
  rfl

open scoped LeanQbe.T in
linked_seg_cert! quartzSimArm64Cert
  armTarget armLayout armLegalTarget armLabelClean quartzSimCanaryUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check quartzSimArm64Img := quartzSimArm64Cert.code
  exports ["qz_canary_sim"]

private theorem quartzSim_arm64_abiClean : abiClean quartzSimArm64Cert.code = true := by
  t_kernel_rfl

private theorem quartzSim_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + quartzSimArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf quartzSimArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def quartzSimRealArm64Raw :
    Realization arm64ByteSem quartzSimCanaryUnit :=
  realizeLinked quartzSimCanaryUnit quartzSimArm64Cert (by decide)
    quartzSimArm64Img.image ["qz_canary_sim"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat quartzSimArm64Img.core))
    (imageHostOf quartzSimArm64Img.core) quartzSimArm64Img.hosts
    quartzSim_arm64_abiClean quartzSim_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `quartzSimCanaryUnit`. -/
public def quartzSimArm64CodeImage : CodeImage := quartzSimArm64Img.image

public theorem quartzSimRealArm64_lift :
    ∀ {fn abi dom post},
      fn ∈ (["qz_canary_sim"] : List Sym) →
      QbeCallSpec quartzSimCanaryUnit fn abi dom post →
      quartzSimArm64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold quartzSimArm64CodeImage
  exact quartzSimRealArm64Raw.lift

/-- Closed host-free AArch64 `byteSem` `Realization` of `quartzSimCanaryUnit` (`<= std3`). -/
@[native_realization] public def quartzSimRealArm64 :
    Realization arm64ByteSem quartzSimCanaryUnit :=
  Realization.mk quartzSimArm64CodeImage ["qz_canary_sim"] quartzSimRealArm64_lift

/-- `"qz_canary_sim"` is exported by `quartzSimRealArm64`. -/
public theorem quartzSimRealArm64_exports : "qz_canary_sim" ∈ quartzSimRealArm64.exports := by
  unfold quartzSimRealArm64
  exact List.Mem.head _

/-- Closed host-free AArch64 `CodeImage.Spec` for `"qz_canary_sim"` (`<= std3`). -/
public theorem quartzSim_arm64_spec :
    quartzSimRealArm64.image.Spec arm64ByteSem quartzSimCanaryDom "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryPost :=
  quartzSimRealArm64.lift quartzSimRealArm64_exports quartzSimCanary_callSpec

#assert_std3 arm64ByteSem_arch
#assert_std3 quartzSimRealArm64
#assert_std3 quartzSimRealArm64_exports
#assert_std3 quartzSim_arm64_spec

end LeanQbeTest.T.Quartz.SimCertArm64
