/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Common.StackAllocContCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StackAllocContCommon

/-!
# Closed AArch64 `byteSem` Realization for SA-1 `Expr.stackalloc` (`StackAllocContArm64`)

Arch-isolated (`0` x86-64 imports, `<= std3`) AArch64 `LinkedCert`, `arm64_image_check`, `abiClean`,
and closed host-free `Realization byteSem saUnit` exporting `["sa_loop_sum", "sa_nested"]`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.StackAllocContArm64

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.Common.StackAllocContCommon

open scoped LeanQbe.T in
linked_seg_cert! saArm64Cert
  armTarget armLayout armLegalTarget armLabelClean saMod
  (hints := live) (chunkSize := 1)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check saArm64Img := saArm64Cert.code exports ["sa_loop_sum", "sa_nested"]

private theorem saArm64_abiClean : abiClean saArm64Cert.code = true := by t_kernel_rfl

private theorem saArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + saArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf saArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def saArm64RealRaw : Realization Arm64.Native.byteSem saUnit :=
  Arm64.Native.realizeLinked saUnit saArm64Cert (by decide)
    saArm64Img.image saExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat saArm64Img.core))
    (imageHostOf saArm64Img.core) saArm64Img.hosts saArm64_abiClean saArm64_noLitAddr

private theorem saLoopSum_arm64_byteSem_spec (x : UInt64) :
    saArm64Img.image.Spec Arm64.Native.byteSem (saDom x) "sa_loop_sum" (saAbi x)
      (saLoopSumPost x) :=
  saArm64RealRaw.lift List.mem_cons_self (saLoopSum_callSpec x)

private theorem saLoopSum_arm64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, saArm64Img.image.Returns Arm64.Native.byteSem "sa_loop_sum" (saAbi x) #[] obs ∧
      saLoopSumPost x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    saArm64RealRaw.exists_returns (P := saLoopSumProc x) List.mem_cons_self (saDom_empty x)
  exact ⟨obs, hret, hpost⟩

private theorem saNested_arm64_byteSem_spec (x : UInt64) :
    saArm64Img.image.Spec Arm64.Native.byteSem (saDom x) "sa_nested" (saAbi x) (saNestedPost x) :=
  saArm64RealRaw.lift (List.mem_cons_of_mem _ List.mem_cons_self) (saNested_callSpec x)

private theorem saNested_arm64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, saArm64Img.image.Returns Arm64.Native.byteSem "sa_nested" (saAbi x) #[] obs ∧
      saNestedPost x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    saArm64RealRaw.exists_returns (P := saNestedProc x)
      (List.mem_cons_of_mem _ List.mem_cons_self) (saDom_empty x)
  exact ⟨obs, hret, hpost⟩

public theorem saArm64_byteSem_total :
    ∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .aarch64 ∧ sem.arch = .aarch64 ∧
      (∀ x : UInt64,
        img.Spec sem (saDom x) "sa_loop_sum" (saAbi x) (saLoopSumPost x) ∧
        (∃ obs, img.Returns sem "sa_loop_sum" (saAbi x) #[] obs ∧ saLoopSumPost x #[] obs) ∧
        img.Spec sem (saDom x) "sa_nested" (saAbi x) (saNestedPost x) ∧
        (∃ obs, img.Returns sem "sa_nested" (saAbi x) #[] obs ∧ saNestedPost x #[] obs)) :=
  ⟨saArm64Img.image, Arm64.Native.byteSem, rfl, rfl, fun x =>
    ⟨saLoopSum_arm64_byteSem_spec x, saLoopSum_arm64_byteSem_exists_returns x,
     saNested_arm64_byteSem_spec x, saNested_arm64_byteSem_exists_returns x⟩⟩

#assert_std3 saArm64_abiClean
#assert_std3 saLoopSum_arm64_byteSem_spec
#assert_std3 saLoopSum_arm64_byteSem_exists_returns
#assert_std3 saNested_arm64_byteSem_spec
#assert_std3 saNested_arm64_byteSem_exists_returns
#assert_std3 saArm64_byteSem_total

end LeanQbeTest.T.Common.StackAllocContArm64
