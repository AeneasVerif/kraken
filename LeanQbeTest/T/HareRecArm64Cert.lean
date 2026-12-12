/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
import LeanQbeTest.T.HareRecCertCommon
import LeanQbe.T.MainCertScc
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.HareRecFixture
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Closed Host-Free AAPCS64 AArch64 `byteSem` Certificates for Recursive `.ha` Modules -/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecArm64Cert

open LeanQbe.T (Sym Fn i64)
open LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbeTest.T.HareRecFixture LeanQbeTest.T.HareRecCertCommon

#eval show Lean.CoreM Unit from do
  LeanQbeTest.T.Common.AxiomAudit.checkNoForbiddenMods "HareRecArm64Cert"
    (← Lean.getEnv).allImportedModuleNames LeanQbeTest.T.Common.AxiomAudit.isForbiddenX64Mod

public def arm64ByteSem : NativeSem := byteSem
public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by unfold arm64ByteSem; rfl

open scoped LeanQbe.T in
compile_linked_budget_scc! factArm64Cert armTarget armLayout armLegalTarget
  armLabelClean surfFactBudgetMod 1 (maxBound := 2048)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check factArm64Img := factArm64Cert.code exports ["fact"]

public def factArm64CodeImage : CodeImage := factArm64Img.image

private theorem factArm64_abiClean : abiClean factArm64Cert.code = true := by t_kernel_rfl

private theorem factArm64_noLitAddr (base : Int64)
    (_ : base.toUInt64.toNat + factArm64Img.image.text.size < 2 ^ 64) :
    noLitAddrProg (imageHostOf factArm64Img.core base).prog = true := by
  rw [imageHostOf_prog]; t_kernel_rfl

public theorem fact_arm64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    factArm64CodeImage.Spec arm64ByteSem (u64Dom1 n) "fact" (u64Abi1 n)
      (fun _ obs => obs.rc = factBV n.toNat) :=
  let himg : ImageOk factArm64Img.image ["fact"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat factArm64Img.core)
  spec_byteSem_of_pinned himg.size_lt factArm64_noLitAddr
    (u64Budget_pinned_spec_of_img arm64Machine (arm64LoadedOk ArmXmlKrakenDecodeRel)
      factArm64Cert factArm64Img.image ["fact"] himg
      (fun base hfit => ⟨(factArm64Img.hosts base hfit).2, (factArm64Img.hosts base hfit).1⟩)
      surfFactBudgetMod_fns_wf (surfFactBudgetMod.toModule.fns[0]'(by decide))
      (List.getElem_mem _) List.mem_cons_self rfl rfl rfl n (factBV n.toNat)
      (fact_cert_sem_generic factArm64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        n.toBitVec (by simpa using hbound)))

public theorem fact6_arm64_byteSem_returns :
    ∃ obs, factArm64CodeImage.Returns arm64ByteSem "fact" (u64Abi1 6) #[] obs ∧ obs.rc = 720#64 :=
  u64Budget_returns_of_spec (fact_arm64_byteSem_spec 6 (by decide))

open scoped LeanQbe.T in
compile_linked_budget_scc! evenOddArm64Cert armTarget armLayout armLegalTarget
  armLabelClean surfEvenOddBudgetMod 2 (maxBound := 2048)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check evenOddArm64Img := evenOddArm64Cert.code exports ["is_even", "is_odd"]

public def evenOddArm64CodeImage : CodeImage := evenOddArm64Img.image

private theorem evenOddArm64_abiClean : abiClean evenOddArm64Cert.code = true := by t_kernel_rfl

private theorem evenOddArm64_noLitAddr (base : Int64)
    (_ : base.toUInt64.toNat + evenOddArm64Img.image.text.size < 2 ^ 64) :
    noLitAddrProg (imageHostOf evenOddArm64Img.core base).prog = true := by
  rw [imageHostOf_prog]; t_kernel_rfl

public theorem even_arm64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddArm64CodeImage.Spec arm64ByteSem (u64Dom1 n) "is_even" (u64Abi1 n)
      (fun _ obs => obs.rc = evenU64 n.toNat) :=
  let himg : ImageOk evenOddArm64Img.image ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat evenOddArm64Img.core)
  spec_byteSem_of_pinned himg.size_lt evenOddArm64_noLitAddr
    (u64Budget_pinned_spec_of_img arm64Machine (arm64LoadedOk ArmXmlKrakenDecodeRel)
      evenOddArm64Cert evenOddArm64Img.image ["is_even", "is_odd"] himg
      (fun base hfit => ⟨(evenOddArm64Img.hosts base hfit).2, (evenOddArm64Img.hosts base hfit).1⟩)
      surfEvenOddBudgetMod_fns_wf (surfEvenOddBudgetMod.toModule.fns[0]'(by decide))
      (List.getElem_mem _) List.mem_cons_self rfl rfl rfl n (evenU64 n.toNat)
      (evenOdd_cert_sem_even_generic evenOddArm64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        n.toBitVec (by simpa using hbound)))

public theorem odd_arm64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddArm64CodeImage.Spec arm64ByteSem (u64Dom1 n) "is_odd" (u64Abi1 n)
      (fun _ obs => obs.rc = oddU64 n.toNat) :=
  let himg : ImageOk evenOddArm64Img.image ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat evenOddArm64Img.core)
  spec_byteSem_of_pinned himg.size_lt evenOddArm64_noLitAddr
    (u64Budget_pinned_spec_of_img arm64Machine (arm64LoadedOk ArmXmlKrakenDecodeRel)
      evenOddArm64Cert evenOddArm64Img.image ["is_even", "is_odd"] himg
      (fun base hfit => ⟨(evenOddArm64Img.hosts base hfit).2, (evenOddArm64Img.hosts base hfit).1⟩)
      surfEvenOddBudgetMod_fns_wf (surfEvenOddBudgetMod.toModule.fns[1]'(by decide))
      (List.getElem_mem _) (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl
      n (oddU64 n.toNat)
      (evenOdd_cert_sem_odd_generic evenOddArm64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        n.toBitVec (by simpa using hbound)))

public theorem even6_arm64_byteSem_returns :
    ∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_even" (u64Abi1 6) #[] obs ∧
      obs.rc = 1#64 :=
  u64Budget_returns_of_spec (even_arm64_byteSem_spec 6 (by decide))

public theorem even5_arm64_byteSem_returns :
    ∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_even" (u64Abi1 5) #[] obs ∧
      obs.rc = 0#64 :=
  u64Budget_returns_of_spec (even_arm64_byteSem_spec 5 (by decide))

public theorem odd5_arm64_byteSem_returns :
    ∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_odd" (u64Abi1 5) #[] obs ∧
      obs.rc = 1#64 :=
  u64Budget_returns_of_spec (odd_arm64_byteSem_spec 5 (by decide))

#assert_std3 arm64ByteSem
#assert_std3 factArm64CodeImage
#assert_std3 evenOddArm64CodeImage
#assert_std3 factArm64_abiClean
#assert_std3 factArm64_noLitAddr
#assert_std3 fact_arm64_byteSem_spec
#assert_std3 fact6_arm64_byteSem_returns
#assert_std3 evenOddArm64_abiClean
#assert_std3 evenOddArm64_noLitAddr
#assert_std3 even_arm64_byteSem_spec
#assert_std3 odd_arm64_byteSem_spec
#assert_std3 even6_arm64_byteSem_returns
#assert_std3 even5_arm64_byteSem_returns
#assert_std3 odd5_arm64_byteSem_returns

end LeanQbeTest.T.HareRecArm64Cert
