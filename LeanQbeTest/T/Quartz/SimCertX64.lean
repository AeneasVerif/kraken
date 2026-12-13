/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Quartz.Sim.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `quartzSimCanaryUnit` (`Quartz.SimCertX64`)

Pattern A x86-64 realization leaf (`0` `Arm64`/`AArch64` imports, `0` public `Amd64` exports,
`<= std3`): compiles `quartzSimCanaryUnit` via `linked_seg_cert!` + `x64_native_image` against the
`292` verbatim Intel XED decode blocks (`LeanQbe.T.Amd64.Native.byteSem`) and exports arch-free
`x64ByteSem : NativeSem` and `@[native_realization] quartzSimRealX64` so `SimDualArchTest` composes
`x86-64` and `AArch64` simultaneously with zero `_root_.Host` / `_root_.Directive` collision.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbeTest.T.Quartz.SimCertX64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz.Sim
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

#eval show Lean.CoreM Unit from do
  for m in (← Lean.getEnv).allImportedModuleNames do
    let s := m.toString
    if (s.splitOn "Arm64").length > 1 || (s.splitOn "AArch64").length > 1 then
      Lean.throwError s!"SimCertX64 imported forbidden Arm module: {s}"

/-- Arch-free handle to `LeanQbe.T.Amd64.Native.byteSem` (`292` Intel XED decode blocks). -/
public def x64ByteSem : NativeSem := byteSem

/-- `x64ByteSem` targets `.x86_64`. -/
public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

open scoped LeanQbe.T in
linked_seg_cert! quartzSimX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean quartzSimCanaryUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image quartzSimX64Img := quartzSimX64Cert.code
  exports ["qz_canary_sim"]

private theorem quartzSim_x64_abiClean : abiClean quartzSimX64Cert.code = true := by
  t_kernel_rfl

private theorem quartzSim_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + quartzSimX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (quartzSimX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck quartzSimX64Img.check base).prog = true
  rw [(checkImage_loaded quartzSimX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def quartzSimRealX64Raw : Realization x64ByteSem quartzSimCanaryUnit :=
  realizeLinked quartzSimCanaryUnit quartzSimX64Cert (by decide)
    quartzSimX64Img ["qz_canary_sim"]
    (ImageOk.of_checkValidNat quartzSimX64Img.valid)
    quartzSimX64Img.hostOf quartzSimX64Img.loaded
    quartzSim_x64_abiClean quartzSim_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `quartzSimCanaryUnit`. -/
@[expose] public def quartzSimX64CodeImage : CodeImage := quartzSimX64Img

public theorem quartzSimRealX64_lift :
    ∀ {fn abi dom post},
      fn ∈ (["qz_canary_sim"] : List Sym) →
      QbeCallSpec quartzSimCanaryUnit fn abi dom post →
      quartzSimX64CodeImage.Spec x64ByteSem dom fn abi post :=
  quartzSimRealX64Raw.lift

/-- Closed host-free x86-64 `byteSem` `Realization` of `quartzSimCanaryUnit` (`<= std3`). -/
@[expose, native_realization] public def quartzSimRealX64 :
    Realization x64ByteSem quartzSimCanaryUnit :=
  Realization.mk quartzSimX64CodeImage ["qz_canary_sim"] quartzSimRealX64_lift

/-- `"qz_canary_sim"` is exported by `quartzSimRealX64`. -/
public theorem quartzSimRealX64_exports : "qz_canary_sim" ∈ quartzSimRealX64.exports :=
  List.Mem.head _

/-- Closed host-free x86-64 `CodeImage.Spec` for `"qz_canary_sim"` (`<= std3`). -/
public theorem quartzSim_x64_spec :
    quartzSimRealX64.image.Spec x64ByteSem quartzSimCanaryDom "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryPost :=
  quartzSimRealX64.lift quartzSimRealX64_exports quartzSimCanary_callSpec

#assert_std3 x64ByteSem_arch
#assert_std3 quartzSimRealX64
#assert_std3 quartzSimRealX64_exports
#assert_std3 quartzSim_x64_spec

end LeanQbeTest.T.Quartz.SimCertX64
