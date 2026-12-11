/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Common.StackallocC0Sa2Common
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
meta import LeanQbeTest.T.Common.StackallocC0Sa2Common

/-!
# Closed AArch64 `byteSem` Realization for SA-2 C0/C++0 `.memOnly` Locals (`StackallocC0Sa2Arm64`)

Arch-isolated (`0` x86-64 imports, `<= std3`) AArch64 `LinkedCert`, `arm64_image_check`, `abiClean`,
and closed host-free `Realization byteSem sa2Unit` exporting
`["c0_sa2_arr_struct", "cpp0_sa2_memonly_raii"]`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.StackallocC0Sa2Arm64

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.Common.StackallocC0Sa2Common

open scoped LeanQbe.T in
linked_seg_cert! sa2Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean sa2Mod
  (hints := live) (chunkSize := 1)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check sa2Arm64Img := sa2Arm64Cert.code
  exports ["c0_sa2_arr_struct", "cpp0_sa2_memonly_raii"]

private theorem sa2Arm64_abiClean : abiClean sa2Arm64Cert.code = true := by t_kernel_rfl

private theorem sa2Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + sa2Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf sa2Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def sa2Arm64RealRaw : Realization Arm64.Native.byteSem sa2Unit :=
  Arm64.Native.realizeLinked sa2Unit sa2Arm64Cert (by decide)
    sa2Arm64Img.image sa2Exports
    (ImageOk.of_checkValidNat (checkImageCore_validNat sa2Arm64Img.core))
    (imageHostOf sa2Arm64Img.core) sa2Arm64Img.hosts sa2Arm64_abiClean sa2Arm64_noLitAddr

private theorem sa2C0_arm64_byteSem_spec (x : UInt64) :
    sa2Arm64Img.image.Spec Arm64.Native.byteSem (sa2Dom x) "c0_sa2_arr_struct" (sa2Abi x)
      (sa2C0Post x) :=
  sa2Arm64RealRaw.lift List.mem_cons_self (sa2C0_callSpec x)

private theorem sa2C0_arm64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, sa2Arm64Img.image.Returns Arm64.Native.byteSem "c0_sa2_arr_struct" (sa2Abi x) #[] obs ∧
      sa2C0Post x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    sa2Arm64RealRaw.exists_returns (P := sa2C0Proc x) List.mem_cons_self (sa2Dom_empty x)
  exact ⟨obs, hret, hpost⟩

private theorem sa2Cpp0_arm64_byteSem_spec (x : UInt64) :
    sa2Arm64Img.image.Spec Arm64.Native.byteSem (sa2Dom x) "cpp0_sa2_memonly_raii" (sa2Abi x)
      (sa2Cpp0Post x) :=
  sa2Arm64RealRaw.lift (List.mem_cons_of_mem _ List.mem_cons_self) (sa2Cpp0_callSpec x)

private theorem sa2Cpp0_arm64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, sa2Arm64Img.image.Returns Arm64.Native.byteSem "cpp0_sa2_memonly_raii" (sa2Abi x)
        #[] obs ∧
      sa2Cpp0Post x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    sa2Arm64RealRaw.exists_returns (P := sa2Cpp0Proc x)
      (List.mem_cons_of_mem _ List.mem_cons_self) (sa2Dom_empty x)
  exact ⟨obs, hret, hpost⟩

public theorem sa2Arm64_byteSem_total :
    ∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .aarch64 ∧ sem.arch = .aarch64 ∧
      (∀ x : UInt64,
        img.Spec sem (sa2Dom x) "c0_sa2_arr_struct" (sa2Abi x) (sa2C0Post x) ∧
        (∃ obs, img.Returns sem "c0_sa2_arr_struct" (sa2Abi x) #[] obs ∧ sa2C0Post x #[] obs) ∧
        img.Spec sem (sa2Dom x) "cpp0_sa2_memonly_raii" (sa2Abi x) (sa2Cpp0Post x) ∧
        (∃ obs, img.Returns sem "cpp0_sa2_memonly_raii" (sa2Abi x) #[] obs ∧
          sa2Cpp0Post x #[] obs)) :=
  ⟨sa2Arm64Img.image, Arm64.Native.byteSem, rfl, rfl, fun x =>
    ⟨sa2C0_arm64_byteSem_spec x, sa2C0_arm64_byteSem_exists_returns x,
     sa2Cpp0_arm64_byteSem_spec x, sa2Cpp0_arm64_byteSem_exists_returns x⟩⟩

#assert_std3 sa2Arm64_abiClean
#assert_std3 sa2C0_arm64_byteSem_spec
#assert_std3 sa2C0_arm64_byteSem_exists_returns
#assert_std3 sa2Cpp0_arm64_byteSem_spec
#assert_std3 sa2Cpp0_arm64_byteSem_exists_returns
#assert_std3 sa2Arm64_byteSem_total

end LeanQbeTest.T.Common.StackallocC0Sa2Arm64
