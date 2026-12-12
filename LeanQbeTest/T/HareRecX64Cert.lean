/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbeTest.T.HareRecFixture
import LeanQbeTest.T.HareRecCertCommon
import LeanQbe.T.MainCertScc
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.HareRecFixture
meta import LeanQbeTest.T.Common.AxiomAudit

/-! # Closed Host-Free SysV x86-64 `byteSem` Certificates for Recursive `.ha` Modules -/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecX64Cert

open LeanQbe.T (Sym Fn i64)
open LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.HareRecFixture LeanQbeTest.T.HareRecCertCommon

#eval show Lean.CoreM Unit from do
  LeanQbeTest.T.Common.AxiomAudit.checkNoForbiddenMods "HareRecX64Cert"
    (← Lean.getEnv).allImportedModuleNames LeanQbeTest.T.Common.AxiomAudit.isForbiddenArmMod

public def x64ByteSem : NativeSem := byteSem
public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by unfold x64ByteSem; rfl

open scoped LeanQbe.T in
compile_linked_budget_scc! factX64Cert x64Target x64Layout x64LegalTarget
  x64LabelClean surfFactBudgetMod 1 (maxBound := 2048)

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image factX64Img := factX64Cert.code exports ["fact"]

public def factX64CodeImage : CodeImage := factX64Img

private theorem factX64_abiClean : abiClean factX64Cert.code = true := by t_kernel_rfl

private theorem factX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + factX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (factX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck factX64Img.check base).prog = true
  rw [(checkImage_loaded factX64Img.check base hfit).1]; t_kernel_rfl

public theorem fact_x64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    factX64CodeImage.Spec x64ByteSem (u64Dom1 n) "fact" (u64Abi1 n)
      (fun _ obs => obs.rc = factBV n.toNat) :=
  let himg : ImageOk factX64Img ["fact"] := ImageOk.of_checkValidNat factX64Img.valid
  spec_byteSem_of_pinned himg.size_lt factX64_noBareRelLabel
    (u64Budget_pinned_spec_of_img x64Machine (x64LoadedOk XedKrakenDecodeRel)
      factX64Cert factX64Img ["fact"] himg
      (fun base hfit => ⟨(factX64Img.loaded base hfit).2, (factX64Img.loaded base hfit).1⟩)
      surfFactBudgetMod_fns_wf (surfFactBudgetMod.toModule.fns[0]'(by decide))
      (List.getElem_mem _) List.mem_cons_self rfl rfl rfl n (factBV n.toNat)
      (fact_cert_sem_generic factX64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        n.toBitVec (by simpa using hbound)))

public theorem fact6_x64_byteSem_returns :
    ∃ obs, factX64CodeImage.Returns x64ByteSem "fact" (u64Abi1 6) #[] obs ∧ obs.rc = 720#64 :=
  u64Budget_returns_of_spec (fact_x64_byteSem_spec 6 (by decide))

open scoped LeanQbe.T in
compile_linked_budget_scc! evenOddX64Cert x64Target x64Layout x64LegalTarget
  x64LabelClean surfEvenOddBudgetMod 2 (maxBound := 2048)

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image evenOddX64Img := evenOddX64Cert.code exports ["is_even", "is_odd"]

public def evenOddX64CodeImage : CodeImage := evenOddX64Img

private theorem evenOddX64_abiClean : abiClean evenOddX64Cert.code = true := by t_kernel_rfl

private theorem evenOddX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + evenOddX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (evenOddX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck evenOddX64Img.check base).prog = true
  rw [(checkImage_loaded evenOddX64Img.check base hfit).1]; t_kernel_rfl

public theorem even_x64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddX64CodeImage.Spec x64ByteSem (u64Dom1 n) "is_even" (u64Abi1 n)
      (fun _ obs => obs.rc = evenU64 n.toNat) :=
  let himg : ImageOk evenOddX64Img ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat evenOddX64Img.valid
  spec_byteSem_of_pinned himg.size_lt evenOddX64_noBareRelLabel
    (u64Budget_pinned_spec_of_img x64Machine (x64LoadedOk XedKrakenDecodeRel)
      evenOddX64Cert evenOddX64Img ["is_even", "is_odd"] himg
      (fun base hfit => ⟨(evenOddX64Img.loaded base hfit).2, (evenOddX64Img.loaded base hfit).1⟩)
      surfEvenOddBudgetMod_fns_wf (surfEvenOddBudgetMod.toModule.fns[0]'(by decide))
      (List.getElem_mem _) List.mem_cons_self rfl rfl rfl n (evenU64 n.toNat)
      (evenOdd_cert_sem_even_generic evenOddX64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        n.toBitVec (by simpa using hbound)))

public theorem odd_x64_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddX64CodeImage.Spec x64ByteSem (u64Dom1 n) "is_odd" (u64Abi1 n)
      (fun _ obs => obs.rc = oddU64 n.toNat) :=
  let himg : ImageOk evenOddX64Img ["is_even", "is_odd"] :=
    ImageOk.of_checkValidNat evenOddX64Img.valid
  spec_byteSem_of_pinned himg.size_lt evenOddX64_noBareRelLabel
    (u64Budget_pinned_spec_of_img x64Machine (x64LoadedOk XedKrakenDecodeRel)
      evenOddX64Cert evenOddX64Img ["is_even", "is_odd"] himg
      (fun base hfit => ⟨(evenOddX64Img.loaded base hfit).2, (evenOddX64Img.loaded base hfit).1⟩)
      surfEvenOddBudgetMod_fns_wf (surfEvenOddBudgetMod.toModule.fns[1]'(by decide))
      (List.getElem_mem _) (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl
      n (oddU64 n.toNat)
      (evenOdd_cert_sem_odd_generic evenOddX64Cert ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        n.toBitVec (by simpa using hbound)))

public theorem even6_x64_byteSem_returns :
    ∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_even" (u64Abi1 6) #[] obs ∧ obs.rc = 1#64 :=
  u64Budget_returns_of_spec (even_x64_byteSem_spec 6 (by decide))

public theorem even5_x64_byteSem_returns :
    ∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_even" (u64Abi1 5) #[] obs ∧ obs.rc = 0#64 :=
  u64Budget_returns_of_spec (even_x64_byteSem_spec 5 (by decide))

public theorem odd5_x64_byteSem_returns :
    ∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_odd" (u64Abi1 5) #[] obs ∧ obs.rc = 1#64 :=
  u64Budget_returns_of_spec (odd_x64_byteSem_spec 5 (by decide))

#assert_std3 x64ByteSem
#assert_std3 factX64CodeImage
#assert_std3 evenOddX64CodeImage
#assert_std3 factX64_abiClean
#assert_std3 factX64_noBareRelLabel
#assert_std3 fact_x64_byteSem_spec
#assert_std3 fact6_x64_byteSem_returns
#assert_std3 evenOddX64_abiClean
#assert_std3 evenOddX64_noBareRelLabel
#assert_std3 even_x64_byteSem_spec
#assert_std3 odd_x64_byteSem_spec
#assert_std3 even6_x64_byteSem_returns
#assert_std3 even5_x64_byteSem_returns
#assert_std3 odd5_x64_byteSem_returns

end LeanQbeTest.T.HareRecX64Cert
